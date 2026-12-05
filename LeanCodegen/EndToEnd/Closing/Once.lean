/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.Closing.Ground

/-!
# The claim of a body that reads once cells

A body that reads an extracted closed term `c` through its once cell, `let x := c`
lowered to `t = once(&c, &c_once, _init_c); x = t;` for the once read `once` of the type of `c`
(`lean_obj_once` for an object type, `lean_uint8_once` to `lean_usize_once` for the unsigned integer
types, `lean_float32_once` and `lean_float_once` for the floating types;
`EmitC.Direct.closedTermReadName`), refines only in the caller worlds whose once cell of `c` is
filled (warm): the warm path of the once read returns the content of the slot `c`, and the cold
path, which calls the trusted cold path of the read (`lean_obj_once_cold`, `lean_uint8_once_cold`
and the others), is not covered. This module states that claim and proves it, for every once read
and every stored value of the type of `c`, for a body certified at the function map of a list of
header links (`Header.ExternLink`), with no names when the list is empty, with a table of the once
cells it reads, anywhere in it:

* `OnceStatics.stored`: the stored values of a table of once cells, which the source primitives
  return for the reads of its names (`Primitives.withWarmCells`), with `OnceStatics.stored_of_mem`
  and `OnceStatics.exists_mem_of_stored`;
* `OnceCallRefines`: `CallRefines` over the primitives that read the warm cells, for every caller
  world in which the table is warm (`OnceStatics.Warm`), the premise that certify prints;
* `CalleeBodyReadyWith.withWarmCells`: a certified body is certified over the primitives that
  read warm cells;
* `lp64OnceIds`: the identifiers of a once read and its cold path in the LP64 context;
* `Closing.Input.onceReadCheck`: the kernel's check of the once read and of its identifiers in the
  lowered function and the lowered file, by name;
* `Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines`: the claim for a body certified with
  the table `cells` of the once cells it reads (`CalleeBodyReadyWith`) at the function map of the
  header links `links`, over the table of their warm cells
  (`CalleeBodyReadyWith.framedLocatedRecursive`, whose `onceRead` steps are
  `LocatedRecursiveWith.onceReadLet`, with the calls of the linked functions refined by
  `Closing.Input.CalleeEntryReady.callsRefine_links`), through the call at one caller world
  (`GeneratedCallee.callRun_at`); `Closing.Input.CalleeEntryReady.onceCellsCallRefines` is its
  instance with no link. Certify's once route applies the first at a body with header calls
  (`Calls.lineHeaders`) and the second otherwise, at the table of the once targets of its body
  (`Closing.Input.onceTarget`, EndToEnd/Closing/OnceCold.lean).
-/

namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The identifiers of the once read `once` with the cold path `onceCold` in the LP64 context: the
source identifiers of `lean_object`, `loc`, `tok`, `init`, `once`, `onceCold` and `_t'1`, with the
once-cell members of `LP64ClightContext.onceCellIdentifiers`. These are the identifiers
`OnceHeaderClight.identifiers` of `lean_obj_once` at `"lean_obj_once"` and `"lean_obj_once_cold"`,
and the identifiers `OnceHeaderClight.scalarIdentifiers` of the scalar once read `kind` at
`kind.onceName` and `kind.onceColdName`, whose functions `ToClight.onceDefinitions` defines. -/
def lp64OnceIds (once onceCold : String) : OnceHeaderClight.Identifiers where
  objectComposite := LP64ClightContext.sourceIdentifier "lean_object"
  cell := LP64ClightContext.onceCellIdentifiers
  slotParameter := LP64ClightContext.sourceIdentifier "loc"
  cellParameter := LP64ClightContext.sourceIdentifier "tok"
  initParameter := LP64ClightContext.sourceIdentifier "init"
  once := LP64ClightContext.sourceIdentifier once
  onceCold := LP64ClightContext.sourceIdentifier onceCold
  callTemporary := LP64ClightContext.sourceIdentifier "_t'1"

/-- The three parameters of a once read are pairwise distinct. -/
theorem lp64OnceIds_separated (once onceCold : String) :
    [(lp64OnceIds once onceCold).slotParameter, (lp64OnceIds once onceCold).cellParameter,
      (lp64OnceIds once onceCold).initParameter].Nodup := by
  show [LP64ClightContext.sourceIdentifier "loc", LP64ClightContext.sourceIdentifier "tok",
    LP64ClightContext.sourceIdentifier "init"].Nodup
  decide +kernel

/-- In the composite environment of both LP64 headers, the `state` of the once cell is at offset
zero. -/
theorem lp64OnceIds_stateOffset (once onceCold : String) (inlineClosure : Bool) :
    FieldLayout.structFieldOffset (Config.lp64WithFacts inlineClosure).composites
        (lp64OnceIds once onceCold).cell.composite (lp64OnceIds once onceCold).cell.state =
      some (Offset.zero, .full) := by
  show FieldLayout.structFieldOffset (Config.lp64WithFacts inlineClosure).composites
      LP64ClightContext.onceCellIdentifiers.composite LP64ClightContext.onceCellIdentifiers.state =
    some (Offset.zero, .full)
  cases inlineClosure <;> decide +kernel

/-- The stored values of the table of once cells `statics`: the value `statics.value name` for the
name of every entry, and none for the other names. -/
def _root_.LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.stored
    (statics : OnceStatics) (name : Name) : Option LeanCodegen.Runtime.Value :=
  if statics.cells.any (·.1 == name) then some (statics.value name) else none

/-- The value of every entry of a table of once cells is stored. -/
theorem _root_.LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.stored_of_mem
    {statics : OnceStatics} {name : Name} {slot cell : Clight.Ident}
    (member : (name, slot, cell) ∈ statics.cells) :
    statics.stored name = some (statics.value name) := by
  have any : statics.cells.any (·.1 == name) = true :=
    List.any_eq_true.mpr ⟨_, member, by simp⟩
  simp [OnceStatics.stored, any]

/-- A name with a stored value is the name of an entry of the table. -/
theorem _root_.LeanCodegen.CompCert.V318.Concrete.Runtime.OnceStatics.exists_mem_of_stored
    {statics : OnceStatics} {name : Name} (stored : (statics.stored name).isSome = true) :
    ∃ slot cell, (name, slot, cell) ∈ statics.cells := by
  unfold OnceStatics.stored at stored
  split at stored
  · rename_i any
    obtain ⟨⟨other, slot, cell⟩, member, same⟩ := List.any_eq_true.mp any
    have : other = name := beq_iff_eq.mp same
    subst this
    exact ⟨slot, cell, member⟩
  · cases stored

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with its calls closed, over the warm once cells `statics`:
in the model of the top-half primitives whose calls of the names of `statics` read their stored
values (`Primitives.withWarmCells statics.stored`) and whose calls of `declaration` run its body
(`Primitives.closeCalls [declaration]`), every terminating run of `code` entered with arguments of
the parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in
`bodyState` gives the conclusion of a `ClightCallRun` of `function` in
`clightModel program (dispatcher program)` at the projection identifiers `dispatcherIds`, from
`state` to `Source.Model.leave state bodyState` with `result` of the generated type of the result
type of `declaration`, for every caller world in which the once cells of `statics` are warm at
`reserved` blocks (`OnceStatics.Warm`: each cell holds the state 1 and its slot, at the memory
chunk `OnceStatics.slotChunk` of the stored value, a target value related to it). That premise is
the claim's: a caller world whose cell is not filled takes the cold path of the once read, which
this claim does not cover.
-/
def OnceCallRefines (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (LeanCodegen.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (LeanCodegen.Runtime.model
          ((Source.Model.prims.withWarmCells statics.stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
      (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
      (temporary : Clight.Ident),
      AllocationStateRelation dispatcherIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      statics.Warm program.input reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (dispatcher program))
          (Clight1FunctionEntry program (dispatcher program))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation dispatcherIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/--
A body certified over the primitives `primitives` is certified over the primitives that read the
warm cells with the stored values `stored` (`Primitives.withWarmCells`), when the context of the
callee calls no name with a stored value as a standard extern (`externs`): an instance of
`CalleeBodyReadyWith.withCall`.
-/
theorem _root_.LeanCodegen.CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith.withWarmCells
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {code : Code .impure}
    {stored : Name → Option LeanCodegen.Runtime.Value}
    (externs :
      ∀ name info cName, (stored name).isSome = true →
        Direct.requireFunction callee.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted pointers cells code) :
    CalleeBodyReadyWith certified program runtime projectionIds P
      (primitives.withWarmCells stored) functions callee counted pointers cells code :=
  ready.withCall (call := (primitives.withWarmCells stored).call)
    (fun name => (stored name).isSome)
    (fun name other _ _ _ _ step =>
      LeanCodegen.Runtime.Primitives.withWarmCells_call_other (primitives := primitives)
        (cells := stored) (name := name) (by cases found : stored name <;> simp_all) ▸ step)
    externs

namespace Closing.Input

variable {input : Input}

/--
The kernel's check of the once read `declaration` of `input` of the closed term `name` through the
once read `once` with the cold path `onceCold`, whose slot, cell and initializer have the
identifiers `slot`, `cell` and `init`: the value of `declaration` is `name` applied to no argument,
of a type whose closed-term read is `once`; `name` is not the declaration of `input`, and the
emitter context of `input` finds it as an ordinary closed-term reference without parameters whose
C names `c`, `c_once` and `_init_c` the LP64 context resolves to `slot`, `cell` and `init`; none
of these and `once` is a parameter or a variable of the lowered function; and the lowered file
defines `init`, found by `List.lookup`.
-/
def onceReadCheck (input : Input) (declaration : LetDecl .impure) (name : Name)
    (once onceCold : String) (slot cell init : Clight.Ident) : Bool :=
  match declaration.value with
  | .fap callee arguments =>
      decide (callee = name) && arguments.isEmpty &&
        decide (Direct.closedTermReadName declaration.type = some once) &&
        !(input.directContext.currentFunction == name) &&
        decide (name ≠ input.declaration.name) &&
        (match Direct.requireFunction input.directContext name with
          | .ok info =>
              (match info.callMode with
                | .ordinary => true
                | _ => false) &&
                decide (info.referenceMode = .closedTerm) && info.signature.params.isEmpty &&
                decide (LP64ClightContext.context.identifier info.cName = some slot) &&
                decide (LP64ClightContext.context.identifier (info.cName ++ "_once") =
                  some cell) &&
                decide (LP64ClightContext.context.identifier info.initName = some init)
          | .error _ => false) &&
        [(lp64OnceIds once onceCold).once, slot, cell, init].all (fun identifier =>
          decide (identifier ∉
            (input.function.parameters ++ input.function.variables).map Prod.fst)) &&
        (input.evaluation.lowered.definitions.lookup init).isSome
  | _ => false

/-- The facts of a passing `onceReadCheck`. -/
structure OnceReadFacts (input : Input) (declaration : LetDecl .impure) (name : Name)
    (once onceCold : String) (slot cell init : Clight.Ident) : Prop where
  valueShape : declaration.value = .fap name #[]
  readName : Direct.closedTermReadName declaration.type = some once
  notCurrent : (input.directContext.currentFunction == name) = false
  notOwn : name ≠ input.declaration.name
  info :
    ∃ info, Direct.requireFunction input.directContext name = .ok info ∧
      info.callMode = .ordinary ∧ info.referenceMode = .closedTerm ∧
      info.signature.params = #[] ∧
      LP64ClightContext.context.identifier info.cName = some slot ∧
      LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell ∧
      LP64ClightContext.context.identifier info.initName = some init
  notLocal :
    ∀ identifier ∈ [(lp64OnceIds once onceCold).once, slot, cell, init],
      identifier ∉ (input.function.parameters ++ input.function.variables).map Prod.fst
  initDefined : ∃ definition, input.evaluation.lowered.definitions.lookup init = some definition

/-- `onceReadCheck` is sound (`OnceReadFacts`). -/
theorem of_onceReadCheck {declaration : LetDecl .impure} {name : Name}
    {once onceCold : String} {slot cell init : Clight.Ident}
    (checked : input.onceReadCheck declaration name once onceCold slot cell init = true) :
    input.OnceReadFacts declaration name once onceCold slot cell init := by
  unfold onceReadCheck at checked
  split at checked
  · rename_i callee arguments value
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      Array.isEmpty_iff] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, readName⟩, notCurrent⟩, notOwn⟩, infoCheck⟩, notLocal⟩,
      initDefined⟩ := checked
    refine ⟨value, readName, notCurrent, notOwn, ?_, notLocal,
      Option.isSome_iff_exists.mp initDefined⟩
    split at infoCheck
    · rename_i info required
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff] at infoCheck
      obtain ⟨⟨⟨⟨⟨mode, reference⟩, parameters⟩, slotResolution⟩, cellResolution⟩,
        initResolution⟩ := infoCheck
      refine ⟨info, required, ?_, reference, parameters, slotResolution, cellResolution,
        initResolution⟩
      revert mode
      generalize info.callMode = callMode
      intro mode
      cases callMode <;> first | rfl | cases mode
    · cases infoCheck
  · cases checked

/-- **The closed calls of a declaration that reads warm cells refine over header links.**
`CalleeEntryReady.callsRefine_links` at the top-half primitives with the partial applications at
the arities of the declaration that read the warm cells of the table `cells` whose stored values
are `value` (`Primitives.withWarmCells`), in every runtime interface `runtime` at the projection
identifiers `projectionIds`, when no name of `cells` is a name of `links` (`apart`): a linked name
has no stored value, so its call is a call of the source model
(`Primitives.withWarmCells_call_other`). -/
theorem CalleeEntryReady.callsRefine_warmLinks (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {cells : List (Name × Clight.Ident × Clight.Ident)} (value : Name → SourceValue)
    (apart : (cells.all fun entry => (links.lookup entry.1).isNone) = true) :
    CallsRefine input.program runtime projectionIds [input.declaration]
      (fun name => links.lookup name)
      (Source.closedCall
        (rt := LeanCodegen.Runtime.model
          ((Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [input.declaration])).withWarmCells
              (OnceStatics.mk cells value).stored))
        [input.declaration]
        ((Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls [input.declaration])).withWarmCells
            (OnceStatics.mk cells value).stored).call
        Source.Model.enter Source.Model.leave) :=
  ready.callsRefine_links linked runtime projectionIds
    fun name _ _ _ _ isLinked call => by
      have unstored : (OnceStatics.mk cells value).stored name = none := by
        cases found : (OnceStatics.mk cells value).stored name with
        | none => rfl
        | some _ =>
          obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored (by rw [found]; rfl)
          have unlinked : links.lookup name = none :=
            Option.isNone_iff_eq_none.mp (List.all_eq_true.mp apart _ member)
          rw [unlinked] at isLinked
          cases isLinked
      rw [LeanCodegen.Runtime.Primitives.withWarmCells_call_other unstored] at call
      exact call

/--
**The body of a declaration that reads once cells and calls header-table functions refines under
its closed calls (claim level 1 under the premise `OnceStatics.Warm` of the caller world).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions, each the function of the table body of its name
over an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or
`UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), and a table `cells` of entries `(c, type, slot, cell)`, none of whose names
is the declaration of the input (`notOwn`), is called by the emitter context of the input as a
standard extern (`externs`) or is a name of `links` (`apart`), when the body `input.code` is
certified over the generated callee `ready.callee body` of the declaration for the top-half
primitives with the partial applications at the arities of the declaration, the function map of the
lookup of `links`, no ground static and the once cells `cells` (`CalleeBodyReadyWith`), at the
runtime `EndToEnd.dispatcher input.program`, then for all source values `value` whose value at the
name of each entry has the IR type of the entry (`GeneratedValueType`), the Clight function
`input.function` refines the body over the table of the slots and cells of `cells` whose stored
values are `value` (`OnceCallRefines`). This covers every once read of
`EmitC.Direct.closedTermReadName` at every `let` of the body, in every arm of its `cases`:
`lean_obj_once` at the object types with a heap or tagged object, and the scalar reads at the scalar
types, next to the calls of the linked functions. The certificate holds over the primitives that
read the warm cells (`CalleeBodyReadyWith.withWarmCells`); its framed simulation is
`CalleeBodyReadyWith.framedLocatedRecursive` at the root frame of the caller's world, where every
cell of the table is filled (`RootFrame.OnceFilled.of_warm` from the premise `OnceStatics.Warm`)
and every read of a name of the table returns its stored value (`Primitives.withWarmCells_call_eq`;
the name is not the declaration, so its closed call is the primitive call). The closed calls refine
over the lookup of `links` (`CalleeEntryReady.callsRefine_warmLinks`): a linked name has no
stored value, so its call is a call of the source model.
-/
theorem CalleeEntryReady.onceCellsLinkedCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (apart : (cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false [] cells input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    OnceCallRefines input.program ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
      input.function input.declaration input.code := by
  have warmReady := CalleeBodyReadyWith.withWarmCells
    (stored := (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).stored)
    (fun other otherInfo cName stored otherRequired => by
      obtain ⟨_, _, member⟩ := OnceStatics.exists_mem_of_stored stored
      obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
      have : entry.1 = other := congrArg Prod.fst same
      subst this
      exact externs entry entryMember otherInfo cName otherRequired)
    bodyReady
  have refined := ready.callsRefine_warmLinks linked (dispatcher input.program) dispatcherIds
    (cells := cells.map fun entry => (entry.1, entry.2.2)) value
    (by rw [List.all_map]; exact apart)
  have returns := (ready.callee body input.program (dispatcher input.program)).returnTypesReady
  change ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code
    at returns
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation
    reservedValid warm related casted
  exact (ready.callee body input.program (dispatcher input.program)).callRun_at
    (invariant := fun _ => True) caller callerLocals callerTemps continuation temporary
    (fun _ _ rootAllocation extension => by
      change FramedLocatedRecursiveOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input.code
      exact FramedLocatedRecursive.on _
        (CalleeBodyReadyWith.framedLocatedRecursive rfl rfl (fun _ _ _ _ _ call => call)
          refined warmReady returns
          (address := fun _ => 0) (GroundStatics.placed_nil _ _ _ _ _)
          (fun _ member => nomatch member) (value := value) valueTyped
          (fun member => fun initSymbol =>
            RootFrame.OnceFilled.of_warm
              (warm.transport extension (Memory.State.PreservesReservedBlocks.refl _ _))
              (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)
              reservedValid initSymbol)
          (fun entry member => fun call => by
            obtain ⟨name, type, slot, cell⟩ := entry
            rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
            · exact LeanCodegen.Runtime.Primitives.withWarmCells_call_eq
                (OnceStatics.stored_of_mem
                  (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)) prim
            · rw [List.mem_singleton] at dMember
              subst dMember
              exact absurd named.symm (notOwn _ member))))
    bound
    (SourceStateTyped.of_bindParams
      (ready.callee body input.program (dispatcher input.program)).parameterTypes typed
      (SourceStateTyped.enter _ state) bound)
    trivial execution relation reservedValid related casted

/--
**The body of a declaration that reads once cells refines under its closed calls (claim level 1
under the premise `OnceStatics.Warm` of the caller world).**

`CalleeEntryReady.onceCellsLinkedCallRefines` with no link: for an input whose `CalleeEntryReady`
holds, the facts `body` of its body (`CalleeBody`), and a table `cells` of entries
`(c, type, slot, cell)`, none of whose names is the declaration of the input (`notOwn`) or is
called by the emitter context of the input as a standard extern (`externs`), when the body
`input.code` is certified over the generated callee `ready.callee body` of the declaration for
the top-half primitives with the partial applications at the arities of the declaration, the
function map with no names, no ground static and the once cells `cells` (`CalleeBodyReadyWith`),
at the runtime `EndToEnd.dispatcher input.program`, then for all source values `value` whose value
at the name of each entry has the IR type of the entry (`GeneratedValueType`), the Clight function
`input.function` refines the body over the table of the slots and cells of `cells` whose stored
values are `value` (`OnceCallRefines`).
-/
theorem CalleeEntryReady.onceCellsCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false []
        cells input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    OnceCallRefines input.program ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
      input.function input.declaration input.code :=
  ready.onceCellsLinkedCallRefines body [] (Header.externLinks_of_headerLinks
    Header.headerLinks_nil) notOwn externs
    (List.all_eq_true.mpr fun _ _ => rfl) bodyReady value valueTyped

end Closing.Input

end LeanCodegen.EndToEnd
