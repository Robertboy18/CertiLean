/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.OnceCold
import CertiLean.EndToEnd.Closing.OnceInitial
import CertiLean.Simulation.Concrete.Body.OnceCells

/-!
# The object once read of a body from a cold or a warm cell

`Closing.Input.ScalarColdRead.located` (EndToEnd/Closing/OnceCold.lean) is the step of a scalar
once read at the head of a body. This module states the step of the object once read
`x = lean_obj_once(&c, &c_once, _init_c);` of an input, whose cold path runs an allocating
initializer and marks its result persistent:

* `Closing.Input.objectOnceColdMember`: the program of every input defines `lean_obj_once_cold`
  as an external named by it at the parameter and result types of `lean_obj_once`, from its
  trusted spec `RuntimeHeaderClight.onceColdSpec`;
* `Closing.Input.ObjectColdRead`: an object once read `let x := c` of the body of an input, the
  `let` that passes `onceReadCheck` at `lean_obj_once`, with the definitions of the once read and
  of its initializer in the lowered file;
* `Closing.Input.ObjectColdRead.located`: in the model of the top-half primitives with the once
  cells `cells` and their initializers `inits` (`Primitives.withOnceCells`), at the runtime with
  the cold paths `onceColdDispatcher`, a recursive simulation of the body after the read at the
  root frame without the slot and the cell of the read extends to the body that starts with the
  read (`LocatedRecursiveWith.onceObjectReadLet`), when the initializer of the read is silent,
  takes no parameter, refines its source run, and returns objects whose reach is made of
  constructors;
* `OnceCellsCallRefines`: the claim of a body over the source model of the caller world's once
  cells with their initializers, from every caller world whose table is cold or warm;
* `Closing.Input.CalleeEntryReady.onceObjectCallRefines`: the claim `OnceCellsCallRefines` of a
  body that starts with an object once read, over the one-entry table of the read, for every
  program;
* `ObjectInitRefines`, `onceInitsAt` and
  `Closing.Input.CalleeEntryReady.onceObjectInitCallRefines`: the premises on the initializer as
  one, the initializers with the one source run at the name of the read, and the claim at them
  under that premise, which certify states;
* the same steps from the caller worlds that satisfy a premise `warm` only, for an initializer
  whose call refines only from such worlds (`ClightCallRunWarm`), as one that reads statics placed
  by the module initializer: `WarmOutsideCell` (`warm` passes to the worlds reached apart from the
  cell of the read), `Closing.Input.ObjectColdRead.locatedWarm`, `OnceCellsCallRefinesWarm`,
  `ObjectInitRefinesWarm` and the claims `Closing.Input.CalleeEntryReady.onceObjectCallRefinesWarm`
  and `onceObjectInitCallRefinesWarm`; each statement above is its instance at the premise that
  always holds (`OnceCellsCallRefines.of_warm`, `ObjectInitRefines.warm`);
* `OnceCellsCallRefines.initial`: the claim `OnceCellsCallRefines` at the initial memory of the
  program (`OnceInitialWith`), where every cell of the table is cold with every source cell
  empty, and the reserved blocks hold every global symbol, for every certify input.

The source model `Primitives.withOnceCells` reads the cells at a fixed table: the claims are about
runs that read the cell once, as a body whose rest reads no once cell does.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing.Input

variable {input : Input}

/--
The program of every input defines the cold path `lean_obj_once_cold` of the object once read as
an external named by it, at the parameter types and the result type of `lean_obj_once`: the
lowering of its trusted spec `RuntimeHeaderClight.onceColdSpec`, which the header of both stages
of `Config.lp64WithFacts` declares.
-/
theorem objectOnceColdMember (input : Input) :
    ∃ external, NamedExternal LP64ClightContext.context "lean_obj_once_cold" external ∧
      ((lp64OnceIds "lean_obj_once" "lean_obj_once_cold").onceCold, .function (.external external
        (OnceHeaderClight.parameterTypes (lp64OnceIds "lean_obj_once" "lean_obj_once_cold"))
        (OnceHeaderClight.objectPointerType (lp64OnceIds "lean_obj_once" "lean_obj_once_cold"))
        Clight.defaultCallingConvention)) ∈ input.program.input.definitions := by
  have specMember : RuntimeHeaderClight.onceColdSpec LP64ClightContext.context ∈
      RuntimeHeaderClight.externalSpecs LP64ClightContext.context :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have certificate : ∀ inlineClosure : Bool,
      Nonempty (RuntimeHeaderClight.ExternalBoundaryCertificate LP64ClightContext.context
        (Config.lp64WithFacts inlineClosure).header
        (RuntimeHeaderClight.onceColdSpec LP64ClightContext.context))
    | false => Clight1.RuntimeHeader.externalBoundaryCertificate_of_build _ _ _ _ specMember
        Config.lp64Facts.header_eq
    | true => GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs specMember (by decide))
        Config.lp64InlineClosureFacts.header_eq
  obtain ⟨⟨identifier, identifier_eq, member⟩⟩ := certificate input.inlineClosure
  have member := input.mem_header (by decide) identifier_eq member
  cases Option.some.inj identifier_eq
  have arguments :
      (RuntimeHeaderClight.onceColdSpec LP64ClightContext.context).arguments =
        OnceHeaderClight.parameterTypes (lp64OnceIds "lean_obj_once" "lean_obj_once_cold") := rfl
  have result :
      (RuntimeHeaderClight.onceColdSpec LP64ClightContext.context).result =
        OnceHeaderClight.objectPointerType (lp64OnceIds "lean_obj_once" "lean_obj_once_cold") :=
    rfl
  refine ⟨ToClight.externalFunction LP64ClightContext.context "lean_obj_once_cold"
    (ToClight.externalSignature
      (RuntimeHeaderClight.onceColdSpec LP64ClightContext.context).arguments
      (RuntimeHeaderClight.onceColdSpec LP64ClightContext.context).result
      Clight.defaultCallingConvention), ⟨_, rfl⟩, ?_⟩
  rw [← arguments, ← result]
  exact input.programCertificate.headerDefinition_mem member

/--
One object once read `let x := c` of the body of `input`: the `let` `declaration` passes the
kernel's check `onceReadCheck` of the read of the closed term `name` through `lean_obj_once` with
the identifiers `slot`, `cell` and `init`, its IR type emits as the slot type `surface`, which
lowers at the LP64 context to `lean_object *`, and the lowered file defines `lean_obj_once` as its
Clight1 body (`onceDefined`) and `init` as the internal function `initFunction` (`initDefined`),
both found by `List.lookup`.
-/
structure ObjectColdRead (input : Input) where
  declaration : LetDecl .impure
  name : Name
  surface : Surface.CType
  slot : Clight.Ident
  cell : Clight.Ident
  init : Clight.Ident
  initFunction : Clight.Function
  checked :
    input.onceReadCheck declaration name "lean_obj_once" "lean_obj_once_cold" slot cell init =
      true
  surfaceEmission : Direct.ofImpureType declaration.type = .ok surface
  slotLowering :
    ToClight.ofType LP64ClightContext.context surface =
      .ok (OnceHeaderClight.objectPointerType (lp64OnceIds "lean_obj_once" "lean_obj_once_cold"))
  onceDefined :
    input.evaluation.lowered.definitions.lookup
        (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").once =
      some (.function (.internal
        (OnceHeaderClight.clight1Function (lp64OnceIds "lean_obj_once" "lean_obj_once_cold"))))
  initDefined :
    input.evaluation.lowered.definitions.lookup init = some (.function (.internal initFunction))

/--
**An object once read from a cold or a warm cell, from the warm caller worlds of its
initializer.** The statement of `ObjectColdRead.located` when every run of the initializer
`initRun` is a run of `read.initFunction` only from the caller worlds that satisfy `warm`
(`ClightCallRunWarm`), and `warm` holds at every larger set of reserved blocks, every world
extending `rootAllocation` and every memory that keeps the `reserved` blocks of `rootMemory`
other than the block of the cell of the read (`warmLater`):
`LocatedRecursiveWith.onceObjectReadLetWarm`. Every input, read and premise `warm`.
-/
theorem ObjectColdRead.locatedWarm (read : ObjectColdRead input)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcher input.program))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcher input.program))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])) →
        ClightSemantics.State (clightModel input.program (onceColdDispatcher input.program)) →
          Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {next : Code .impure}
    (loweredFunction : lowered.function = input.function)
    (initFound : inits read.name = some initRun)
    (initParameters : read.initFunction.parameters = [])
    (initRefines :
      ∀ {state initialized result}, initRun state initialized result →
        ClightCallRunWarm warm input.program (dispatcher input.program) dispatcherIds
          read.initFunction (fun _ => True) [] state initialized result)
    (warmLater :
      ∀ cellBlock, (Global.ofProgram input.program.input).findSymbol read.cell = some cellBlock →
      ∀ (later : Block → Prop) (laterAllocation : BlockAllocation) (laterMemory : Memory.State),
        (∀ block, reserved block → later block) → rootAllocation.Extends laterAllocation →
        rootMemory.PreservesReservedBlocks (fun block => reserved block ∧ block ≠ cellBlock)
          laterMemory →
        warm later laterAllocation laterMemory)
    (initKeeps :
      ∀ {state initialized result}, initRun state initialized result →
        initialized.locals = state.locals)
    (initTyped :
      ∀ {state initialized result}, initRun state initialized result →
        GeneratedValueType result read.declaration.type)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result)
    (storedTyped :
      ∀ value, cells read.name = some value → GeneratedValueType value read.declaration.type)
    (member : (read.name, read.slot, read.cell) ∈ statics.cells)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value read.name))
    (related : statics.ColdOrWarm input.program.input cells reserved rootAllocation rootMemory)
    (globalsReserved :
      ∀ identifier block,
        (Global.ofProgram input.program.input).findSymbol identifier = some block →
          reserved block)
    (nextRecursive :
      LocatedRecursiveWith
        (some ⟨fun block => reserved block ∧
          (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
            (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block,
          rootMemory, returnType⟩) none
        input.program (onceColdDispatcher input.program)
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
      input.program (onceColdDispatcher input.program)
      ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
      dispatcherIds input.directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let read.declaration next) clightTail root := by
  have facts := of_onceReadCheck read.checked
  obtain ⟨info, required, callMode, referenceMode, parameters, slotResolution,
    cellResolution, initResolution⟩ := facts.info
  have namesNodup : (input.program.input.definitions.map Prod.fst).Nodup :=
    input.programCertificate.definitionNamesNodup
  obtain ⟨_, named, coldMember⟩ := input.objectOnceColdMember
  have coldSeparated :
      (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").onceCold ∉
        [(lp64OnceIds "lean_obj_once" "lean_obj_once_cold").slotParameter,
          (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").cellParameter,
          (lp64OnceIds "lean_obj_once" "lean_obj_once_cold").initParameter] := by
    show LP64ClightContext.sourceIdentifier "lean_obj_once_cold" ∉
      [LP64ClightContext.sourceIdentifier "loc", LP64ClightContext.sourceIdentifier "tok",
        LP64ClightContext.sourceIdentifier "init"]
    decide +kernel
  let initTarget :=
    (Laws.globalEnvironment input.program (dispatcher input.program)
      rootMemory).resolveFunctionMemberWithoutLocals namesNodup
      (input.lowered_function_mem read.initDefined)
  exact LocatedRecursiveWith.onceObjectReadLetWarm
    (ids := lp64OnceIds "lean_obj_once" "lean_obj_once_cold") (statics := statics)
    (cells := cells)
    facts.valueShape read.surfaceEmission read.slotLowering facts.readName facts.notCurrent
    required callMode referenceMode parameters rfl rfl slotResolution cellResolution
    initResolution (loweredFunction ▸ facts.notLocal) namesNodup
    (input.lowered_function_mem read.onceDefined)
    (lp64OnceIds_separated "lean_obj_once" "lean_obj_once_cold")
    (lp64OnceIds_stateOffset "lean_obj_once" "lean_obj_once_cold" input.inlineClosure)
    named coldMember coldSeparated initTarget.symbol initTarget.findFunction initParameters
    initRefines warmLater (OnceColdRuntimeLayer.InitSilent.of_trace_eq fun _ => rfl) initObject reach
    (fun call empty => by
      rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
      · rw [CertiLean.Runtime.Primitives.withOnceCells_call_cold empty initFound] at prim
        exact prim.2
      · rw [List.mem_singleton] at dMember
        subst dMember
        exact absurd named.symm facts.notOwn)
    related member storedObject globalsReserved (fun _ kept => kept.1) (fun _ kept => kept.2)
    (fun call => by
      rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
      · exact CertiLean.Runtime.Primitives.withOnceCells_reads initFound initKeeps initTyped
          storedTyped prim
      · rw [List.mem_singleton] at dMember
        subst dMember
        exact absurd named.symm facts.notOwn)
    trivial nextRecursive

/--
**An object once read from a cold or a warm cell.** In the model of the top-half primitives with
the once cells `cells` and their initializers `inits` whose calls of the declaration of `input`
run its body, at the runtime with the cold paths `onceColdDispatcher input.program`, a recursive
simulation `LocatedRecursiveWith` of the body `next` at the root frame of the `reserved` blocks
other than the slot and the cell of the read extends to the body `let x := c; next` at the root
frame `⟨reserved, rootMemory, returnType⟩`, when the entry of the read is in `statics` with an
object stored value, the table `statics` is cold or warm at `reserved` against `cells`, the
`reserved` blocks hold every global symbol, every stored value of the cell has the IR type of the
`let`, and the initializer `initRun` of the read: takes no parameter, keeps the local variables,
returns objects of that type whose reach is made of constructors, and each of its runs is the
run of `read.initFunction` at `dispatcher input.program` (`ClightCallRun`). It is
`ObjectColdRead.locatedWarm` at the premise on the caller worlds that always holds.
-/
theorem ObjectColdRead.located (read : ObjectColdRead input)
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel input.program (onceColdDispatcher input.program))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel input.program (onceColdDispatcher input.program))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (CertiLean.Runtime.model
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration]))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])) →
        ClightSemantics.State (clightModel input.program (onceColdDispatcher input.program)) →
          Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {next : Code .impure}
    (loweredFunction : lowered.function = input.function)
    (initFound : inits read.name = some initRun)
    (initParameters : read.initFunction.parameters = [])
    (initRefines :
      ∀ {state initialized result}, initRun state initialized result →
        ClightCallRun input.program (dispatcher input.program) dispatcherIds read.initFunction
          (fun _ => True) [] state initialized result)
    (initKeeps :
      ∀ {state initialized result}, initRun state initialized result →
        initialized.locals = state.locals)
    (initTyped :
      ∀ {state initialized result}, initRun state initialized result →
        GeneratedValueType result read.declaration.type)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result)
    (storedTyped :
      ∀ value, cells read.name = some value → GeneratedValueType value read.declaration.type)
    (member : (read.name, read.slot, read.cell) ∈ statics.cells)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value read.name))
    (related : statics.ColdOrWarm input.program.input cells reserved rootAllocation rootMemory)
    (globalsReserved :
      ∀ identifier block,
        (Global.ofProgram input.program.input).findSymbol identifier = some block →
          reserved block)
    (nextRecursive :
      LocatedRecursiveWith
        (some ⟨fun block => reserved block ∧
          (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
            (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block,
          rootMemory, returnType⟩) none
        input.program (onceColdDispatcher input.program)
        ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
        dispatcherIds input.directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail
        root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none
      input.program (onceColdDispatcher input.program)
      ((Source.Model.prims.withOnceCells cells inits).closeCalls [input.declaration])
      dispatcherIds input.directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.let read.declaration next) clightTail root :=
  read.locatedWarm loweredFunction initFound initParameters
    (fun run => ClightCallRun.warm _ (initRefines run)) (fun _ _ _ _ _ _ _ _ => trivial) initKeeps
    initTyped initObject reach storedTyped member storedObject related globalsReserved
    nextRecursive

end Closing.Input

/--
**The claim of a body that reads once cells with their initializers, from every caller world whose
once cells are cold or warm.** For every source cells `cells` that fill only names with an
initializer in `inits`: in the model of the top-half primitives with the once cells `cells` and
their initializers `inits` (`Primitives.withOnceCells`) whose calls of `declaration` run its body
(`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with arguments of
the parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result`
in `bodyState` gives, for every caller world `allocation` that relates `state` to `memory` at
valid `reserved` blocks that hold every global symbol, in which the table `statics` is cold or warm
against `cells` (`OnceStatics.ColdOrWarm`) and whose filled cells hold the stored values of
`statics`, for every argument word related to the arguments and cast to the parameter types of
`function`, and for every caller frame, a run of the call of `function` in
`clightModel program (onceColdDispatcher program)` back to the caller frame with a result word in
the result temporary, in a memory that keeps the blocks of `statics.OutsideCells program.input
reserved`, in a world extending `allocation` that relates `Source.Model.leave state bodyState` to
it at `reserved`, with the result word related to `result`, of the generated type of the result
type of `declaration`. It is `OnceColdCallRefines` with the source model of the caller world's
cells instead of the warm reads of the stored values: a read of an empty cell runs its
initializer, which may allocate.
-/
def OnceCellsCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (cells : Name → Option SourceValue),
    (∀ name, (cells name).isSome = true → (inits name).isSome = true) →
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcher program)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcher program)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      (∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block) →
      statics.ColdOrWarm program.input cells reserved allocation memory →
      (∀ name value, cells name = some value → value = statics.value name) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (onceColdDispatcher program) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (onceColdDispatcher program))
          (Clight1FunctionEntry program (onceColdDispatcher program))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks (statics.OutsideCells program.input reserved)
          finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/--
`OnceCellsCallRefines` from the caller worlds that satisfy `warm` only: the same claim with the
premise `warm reserved allocation memory` on the caller world, after the table `statics` is cold
or warm there. A body whose once read runs an initializer that refines only from such worlds (an
initializer that reads statics placed by the module initializer) has this claim.
-/
def OnceCellsCallRefinesWarm (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (statics : OnceStatics)
    (inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (cells : Name → Option SourceValue),
    (∀ name, (cells name).isSome = true → (inits name).isSome = true) →
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withOnceCells cells inits).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals :
        ClightSemantics.LocalEnvironment (clightModel program (onceColdDispatcher program)))
      (callerTemps :
        ClightSemantics.TempEnvironment (clightModel program (onceColdDispatcher program)))
      (continuation :
        ClightSemantics.Continuation (clightModel program (onceColdDispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      (∀ identifier block,
        (Global.ofProgram program.input).findSymbol identifier = some block → reserved block) →
      statics.ColdOrWarm program.input cells reserved allocation memory →
      warm reserved allocation memory →
      (∀ name value, cells name = some value → value = statics.value name) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (onceColdDispatcher program) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (onceColdDispatcher program))
          (Clight1FunctionEntry program (onceColdDispatcher program))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks (statics.OutsideCells program.input reserved)
          finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- At the premise on the caller worlds that always holds, `OnceCellsCallRefinesWarm` is
`OnceCellsCallRefines`. -/
theorem OnceCellsCallRefines.of_warm {program : CheckedProgram} {statics : OnceStatics}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      OnceCellsCallRefinesWarm (fun _ _ _ => True) program statics inits function declaration
        code) :
    OnceCellsCallRefines program statics inits function declaration code :=
  fun cells within arguments state entryState result bodyState typed bound execution reserved
      allocation memory argumentValues caller callerLocals callerTemps continuation temporary
      relation valid globalsReserved coldOrWarm filled related casted =>
    refines cells within arguments state entryState result bodyState typed bound execution
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation valid globalsReserved coldOrWarm trivial filled related casted

/--
The premise of the object cold claim on the initializer `initFunction` of a once cell and the
source run `initRun` of its closed term at the IR type `type`: `initFunction` has no parameter,
and every run of `initRun` from `state` to `initialized` with the result `result` keeps the local
variables, returns an object of the type `type` whose reach in the heap of `initialized` is made
of constructors (`ConstructorReach`), and is a run of the call of `initFunction` in
`clightModel program (dispatcher program)` from no argument (`ClightCallRun` at `dispatcherIds`).
-/
def ObjectInitRefines (program : CheckedProgram) (initFunction : Clight.Function)
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)
    (type : Lean.Expr) : Prop :=
  initFunction.parameters = [] ∧
    ∀ {state initialized result}, initRun state initialized result →
      ClightCallRun program (dispatcher program) dispatcherIds initFunction (fun _ => True) []
          state initialized result ∧
        initialized.locals = state.locals ∧ GeneratedValueType result type ∧
        CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result

/--
The premise `ObjectInitRefines` of the object cold claim on the initializer `initFunction` of a
once cell and the source run `initRun` of its closed term at the IR type `type`, with the Clight
run of `initFunction` from no argument asked from the caller worlds that satisfy `warm` only
(`ClightCallRunWarm`): `initFunction` has no parameter, and every run of `initRun` keeps the local
variables, returns an object of the type `type` whose reach in the final heap is made of
constructors, and is such a run of the call of `initFunction`.
-/
def ObjectInitRefinesWarm (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (initFunction : Clight.Function)
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)
    (type : Lean.Expr) : Prop :=
  initFunction.parameters = [] ∧
    ∀ {state initialized result}, initRun state initialized result →
      ClightCallRunWarm warm program (dispatcher program) dispatcherIds initFunction
          (fun _ => True) [] state initialized result ∧
        initialized.locals = state.locals ∧ GeneratedValueType result type ∧
        CertiLean.Runtime.Value.IsObject result ∧ ConstructorReach initialized.heap result

/-- `ObjectInitRefines` gives `ObjectInitRefinesWarm warm` for every premise `warm` on the caller
worlds: a run from every world is a run from those that satisfy `warm` (`ClightCallRun.warm`).
Every program, initializer and source run. -/
theorem ObjectInitRefines.warm {program : CheckedProgram} {initFunction : Clight.Function}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {type : Lean.Expr} (refines : ObjectInitRefines program initFunction initRun type)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) :
    ObjectInitRefinesWarm warm program initFunction initRun type :=
  ⟨refines.1, fun run =>
    let facts := refines.2 run
    ⟨facts.1.warm warm, facts.2⟩⟩

/--
`warm` passes from a caller world to the worlds reached from it apart from the cell `cell`: when
`warm` holds at the reserved blocks `reserved`, the allocation `allocation` and the memory
`memory`, it holds at every larger set of reserved blocks, every allocation extending
`allocation` and every memory that keeps the `reserved` blocks of `memory` other than the block of
`cell`. The cold path of an object once read runs its initializer in such a world: after the
entry of `lean_obj_once`, which allocates its locals, and the store into the lock word of the
cell.
-/
def WarmOutsideCell (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (input : Clight.ProgramInput) (cell : Clight.Ident) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
    warm reserved allocation memory →
  ∀ cellBlock, (Global.ofProgram input).findSymbol cell = some cellBlock →
  ∀ (later : Block → Prop) (laterAllocation : BlockAllocation) (laterMemory : Memory.State),
    (∀ block, reserved block → later block) → allocation.Extends laterAllocation →
    memory.PreservesReservedBlocks (fun block => reserved block ∧ block ≠ cellBlock)
      laterMemory →
    warm later laterAllocation laterMemory

/-- The initializers with the source run `initRun` at the name `closed` and no initializer at any
other name. -/
def onceInitsAt (closed : Name)
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :
    Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :=
  fun name => if name = closed then some initRun else none

namespace Closing.Input

variable {input : Input}

/--
**The body of a declaration that starts with an object once read refines from the warm caller
worlds of its initializer.** The statement of `CalleeEntryReady.onceObjectCallRefines` when every
run of the initializer `initRun` is a run of `read.initFunction` only from the caller worlds that
satisfy `warm` (`ClightCallRunWarm`) and `warm` passes to the worlds reached from a caller world
apart from the cell of the read (`WarmOutsideCell`): the claim from the caller worlds that satisfy
`warm` (`OnceCellsCallRefinesWarm`). The read is `ObjectColdRead.locatedWarm` at the root frame
of the caller's world. Every input, read and premise `warm`.
-/
theorem CalleeEntryReady.onceObjectCallRefinesWarm (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (read : ObjectColdRead input) {next : Code .impure}
    (shape : input.code = .let read.declaration next)
    (unlinked : links.lookup read.name = none)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : Name → SourceValue)
    (valueTyped : GeneratedValueType (value read.name) read.declaration.type)
    (storedObject : CertiLean.Runtime.Value.IsObject (value read.name))
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (initFound : inits read.name = some initRun)
    (initsAt : ∀ name, (inits name).isSome = true → name = read.name)
    (initParameters : read.initFunction.parameters = [])
    (initRefines :
      ∀ {state initialized result}, initRun state initialized result →
        ClightCallRunWarm warm input.program (dispatcher input.program) dispatcherIds
          read.initFunction (fun _ => True) [] state initialized result)
    (warmOutside : WarmOutsideCell warm input.program.input read.cell)
    (initKeeps :
      ∀ {state initialized result}, initRun state initialized result →
        initialized.locals = state.locals)
    (initTyped :
      ∀ {state initialized result}, initRun state initialized result →
        GeneratedValueType result read.declaration.type)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result) :
    OnceCellsCallRefinesWarm warm input.program ⟨[(read.name, read.slot, read.cell)], value⟩ inits
      input.function input.declaration input.code := by
  intro cells cellsWithin arguments state entryState result bodyState typed bound execution
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation reservedValid globalsReserved coldOrWarm warmCaller filled related casted
  have facts := of_onceReadCheck read.checked
  have noInit : ∀ name, (inits name).isSome = false → cells name = none ∧ inits name = none :=
    fun name unset => by
      have initNone : inits name = none := Option.isNone_iff_eq_none.mp (by simpa using unset)
      refine ⟨?_, initNone⟩
      cases found : cells name with
      | none => rfl
      | some _ =>
        have := cellsWithin name (by rw [found]; rfl)
        rw [initNone] at this
        cases this
  have cellsReady := CalleeBodyReadyWith.withCall
    (call :=
      ((Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).withOnceCells
        cells inits).call)
    (fun name => (inits name).isSome)
    (fun name unset _ _ _ _ step => by
      obtain ⟨empty, initNone⟩ := noInit name unset
      rw [CertiLean.Runtime.Primitives.withOnceCells_call_other empty initNone] at step
      exact step)
    (fun other otherInfo cName set otherRequired => by
      have named := initsAt other set
      subst named
      obtain ⟨info, required, callMode, -⟩ := facts.info
      have : otherInfo = info := Except.ok.inj (otherRequired.symm.trans required)
      subst this
      rw [callMode]
      exact fun mode => nomatch mode)
    (fun other set => by
      have named := initsAt other set
      subst named
      exact unlinked)
    bodyReady
  have returns :
      ReturnTypeReadiness.CodeReady input.directContext input.declaration.type
        (.let read.declaration next) := by
    have returns :=
      (ready.callee body input.program (onceColdDispatcher input.program)).returnTypesReady
    change ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code
      at returns
    rw [shape] at returns
    exact returns
  have refined := ready.callsRefine_links linked (onceColdDispatcher input.program) dispatcherIds
    (primitives :=
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).withOnceCells
        cells inits)
    fun name _ _ _ _ isLinked call => by
      have unset : (inits name).isSome = false := by
        cases found : inits name with
        | none => rfl
        | some _ =>
          have named := initsAt name (by rw [found]; rfl)
          subst named
          rw [unlinked] at isLinked
          cases isLinked
      obtain ⟨empty, initNone⟩ := noInit name unset
      rw [CertiLean.Runtime.Primitives.withOnceCells_call_other empty initNone] at call
      exact call
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, kept,
      finalRelation, resultRelated, resultTyped⟩ :=
    (ready.callee body input.program (onceColdDispatcher input.program)).callRun_kept
      (kept := fun block => reserved block ∧
        (Global.ofProgram input.program.input).findSymbol read.slot ≠ some block ∧
          (Global.ofProgram input.program.input).findSymbol read.cell ≠ some block)
      (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
      (fun _ _ rootAllocation rootExtension => by
        change LocatedRecursiveWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input.code
        rw [shape]
        exact LocatedRecursiveWith.intro
          fun premises located sourceTyped _ frameExtension preserved sourceExecution =>
          (read.locatedWarm rfl initFound initParameters initRefines
            (fun cellBlock symbol later laterAllocation laterMemory widen extension frame =>
              warmOutside reserved allocation memory warmCaller cellBlock symbol later
                laterAllocation laterMemory widen (rootExtension.trans extension) frame)
            initKeeps initTyped initObject reach (fun stored found => filled _ stored found ▸ valueTyped)
            List.mem_cons_self storedObject
            (coldOrWarm.transport rootExtension (Memory.State.PreservesReservedBlocks.refl _ _))
            globalsReserved
            (CalleeBodyReady.framedLocatedRecursive rfl rfl (fun _ _ _ _ _ call => call) refined
              (fun _ _ => CallsRefineWith.entries_of_unmapped
                (Header.lookup_eq_none_of_externLinks linked ready.undeclared) refined) cellsReady
              returns.letDecl_next)).elim
            premises located sourceTyped trivial frameExtension preserved sourceExecution)
      bound
      (SourceStateTyped.of_bindParams
        (ready.callee body input.program (onceColdDispatcher input.program)).parameterTypes
        typed (SourceStateTyped.enter _ state) bound)
      trivial execution relation reservedValid
      (related.nonvoid (bindParams_length_eq_of_some bound)
        (ready.callee body input.program (onceColdDispatcher input.program)).parameters_length
        casted)
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension,
    kept.mono fun _ outsideCells => ⟨outsideCells.1, outsideCells.2 _ List.mem_cons_self⟩,
    finalRelation, resultRelated, resultTyped⟩

/--
**The body of a declaration that starts with an object once read refines under its closed calls
from a cold or a warm cell (claim level 1 under the premises of the caller world and of the
initializer).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions (`Header.ExternLink`), a body
`input.code = let x := c; next` whose `let` is the object once read `read` (`ObjectColdRead`) of a
name that is no name of `links`, and a continuation `next` certified over the generated callee of
the declaration for the top-half primitives with the partial applications at the arities of the
declaration and the function map of the lookup of `links` (`CalleeBodyReady`), at the runtime with
the cold paths `onceColdDispatcher input.program`, then for every stored object `value read.name`
of the IR type of the `let` and every initializers `inits` that give the name of the read, and no
other name, the initializer `initRun` whose runs keep the locals, return objects of that type whose
reach is made of constructors and are runs of `read.initFunction` without parameters
(`ClightCallRun`, a premise), the Clight function `input.function` refines the body over the
one-entry table of the read whose stored value is `value` (`OnceCellsCallRefines`). The read is
`ObjectColdRead.located` at the root frame of the caller's world, the call is
`GeneratedCallee.callRun_kept` at the blocks of that frame other than the slot and the cell of the
read, the continuation is certified over the primitives with the once cells
(`CalleeBodyReadyWith.withCall`: the only replaced name is the read's, which the context calls as
no standard extern), and the closed calls refine over the lookup of `links`
(`CalleeEntryReady.callsRefine_links`: a linked name has neither a cell nor an initializer). It is
`CalleeEntryReady.onceObjectCallRefinesWarm` at the premise on the caller worlds that always
holds.
-/
theorem CalleeEntryReady.onceObjectCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (read : ObjectColdRead input) {next : Code .impure}
    (shape : input.code = .let read.declaration next)
    (unlinked : links.lookup read.name = none)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : Name → SourceValue)
    (valueTyped : GeneratedValueType (value read.name) read.declaration.type)
    (storedObject : CertiLean.Runtime.Value.IsObject (value read.name))
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    (initFound : inits read.name = some initRun)
    (initsAt : ∀ name, (inits name).isSome = true → name = read.name)
    (initParameters : read.initFunction.parameters = [])
    (initRefines :
      ∀ {state initialized result}, initRun state initialized result →
        ClightCallRun input.program (dispatcher input.program) dispatcherIds read.initFunction
          (fun _ => True) [] state initialized result)
    (initKeeps :
      ∀ {state initialized result}, initRun state initialized result →
        initialized.locals = state.locals)
    (initTyped :
      ∀ {state initialized result}, initRun state initialized result →
        GeneratedValueType result read.declaration.type)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result) :
    OnceCellsCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩ inits
      input.function input.declaration input.code :=
  OnceCellsCallRefines.of_warm (ready.onceObjectCallRefinesWarm body links linked read shape
    unlinked bodyReady value valueTyped storedObject initFound initsAt initParameters
    (fun run => ClightCallRun.warm _ (initRefines run)) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    initKeeps initTyped initObject reach)

/-- `CalleeEntryReady.onceObjectCallRefinesWarm` at the initializers `onceInitsAt read.name
initRun`, with the premises on the initializer as one, `ObjectInitRefinesWarm warm`: the claim
from the caller worlds that satisfy `warm` at an object once read at the head of a body. -/
theorem CalleeEntryReady.onceObjectInitCallRefinesWarm (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (read : ObjectColdRead input) {next : Code .impure}
    (shape : input.code = .let read.declaration next)
    (unlinked : links.lookup read.name = none)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (value : Name → SourceValue)
    (valueTyped : GeneratedValueType (value read.name) read.declaration.type)
    (storedObject : CertiLean.Runtime.Value.IsObject (value read.name))
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)
    (init : ObjectInitRefinesWarm warm input.program read.initFunction initRun
      read.declaration.type)
    (warmOutside : WarmOutsideCell warm input.program.input read.cell) :
    OnceCellsCallRefinesWarm warm input.program ⟨[(read.name, read.slot, read.cell)], value⟩
      (onceInitsAt read.name initRun) input.function input.declaration input.code :=
  ready.onceObjectCallRefinesWarm body links linked read shape unlinked bodyReady value valueTyped
    storedObject (by simp [onceInitsAt])
    (fun name set => by
      by_cases named : name = read.name
      · exact named
      · simp [onceInitsAt, named] at set)
    init.1 (init.2 · |>.1) warmOutside (init.2 · |>.2.1) (init.2 · |>.2.2.1) (init.2 · |>.2.2.2.1)
    (init.2 · |>.2.2.2.2)

/-- `CalleeEntryReady.onceObjectCallRefines` at the initializers `onceInitsAt read.name initRun`,
with the premises on the initializer as one, `ObjectInitRefines`: the claim of certify at an
object once read at the head of a body. It is
`CalleeEntryReady.onceObjectInitCallRefinesWarm` at the premise that always holds. -/
theorem CalleeEntryReady.onceObjectInitCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (read : ObjectColdRead input) {next : Code .impure}
    (shape : input.code = .let read.declaration next)
    (unlinked : links.lookup read.name = none)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : Name → SourceValue)
    (valueTyped : GeneratedValueType (value read.name) read.declaration.type)
    (storedObject : CertiLean.Runtime.Value.IsObject (value read.name))
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)
    (init : ObjectInitRefines input.program read.initFunction initRun read.declaration.type) :
    OnceCellsCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩
      (onceInitsAt read.name initRun) input.function input.declaration input.code :=
  OnceCellsCallRefines.of_warm (ready.onceObjectInitCallRefinesWarm body links linked read shape
    unlinked bodyReady value valueTyped storedObject initRun (init.warm _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial))

end Closing.Input

/-- **The object cold claim at the initial memory.** For a certify input, the claim
`OnceCellsCallRefines` over a table of once cells that passes `OnceStatics.cellsDefinedCheck` on
the lowered definitions at the chunks `chunk`, each at least as wide as the slot chunk of the
stored value of its cell (`fits`), holds at the initial memory of the program
(`OnceInitialWith.of_cellsDefinedCheck`). There the source cells `fun _ => none` meet every
premise of the claim on the caller world's cells: the table is cold or warm against them, and no
cell is filled. -/
theorem OnceCellsCallRefines.initial {input : Closing.Input} {statics : OnceStatics}
    {inits :
      Name → Option (CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop)}
    {chunk : Lean.Name → Clight.MemoryChunk} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (fits : ∀ entry ∈ statics.cells,
      Memory.chunkSize (OnceStatics.slotChunk (statics.value entry.1)) ≤
        Memory.chunkSize (chunk entry.1))
    (checked :
      OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions statics.cells chunk =
        true)
    (refines : OnceCellsCallRefines input.program statics inits function declaration code) :
    OnceInitialWith input.program statics
      (OnceCellsCallRefines input.program statics inits function declaration code) :=
  OnceInitialWith.of_cellsDefinedCheck fits checked refines

end CertiLean.EndToEnd
