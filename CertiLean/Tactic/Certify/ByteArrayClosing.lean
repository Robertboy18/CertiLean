/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.ByteArrayReads
import CertiLean.Tactic.Certify.NatClosing

/-!
# The claim of a body with reads of a byte array

The source model of the claims of the callee route, `Source.Model.prims.closeCalls`, has no call
of `ByteArray.size`, `ByteArray.get`, `ByteArray.validateUTF8`, `ByteArray.decEq` or
`ByteArray.decidableLT`, whose C functions `lean_byte_array_size`, `lean_byte_array_fget`,
`lean_string_validate_utf8`, `lean_sarray_dec_eq` and `lean_byte_array_dec_lt` are runtime
functions: a body that reads a byte array has no
terminating run past the read. The claim of this module is at the source model with the calls of
the table of the reads, `(Source.Model.prims.withTable Source.Model.ByteArrayOp.table).closeCalls
P`: there a call of the name of a read that no declaration of `P` has is its step, and the run
continues with its result bound to the destination of the `let`. The C side is the run of the
function under the MPZ tie `MpzTied ghost entry` at a ghost of the route together with the
byte array tie `PayloadTie ByteArrayHeld` (every byte array object of the source heap is a byte
array of its bytes in memory), at a runtime that includes the contract of each read that the
program defines (`ByteArrayCall.entry`), in a program whose definitions at the C names of the
reads are their external functions (`ByteArrayCall.callee`).

* `ReadyCallee.bodiesRefineAt_withByteArrays`: the bodies of a module refine at the source model
  with the calls of the table (`BodiesRefineAtEntries` at `primitives.withTable
  Source.Model.ByteArrayOp.table`) when the calls of the table refine (`bytes`) and the function
  map maps no name of a read. The body simulation is
  `CalleeBodyReadyWith.framedLocatedRecursive_withinBytes`, where no call of the `Array` table, of
  the `Nat` table or of an exact quotient runs (`TableCallsRefineAt.of_closedCall`, by
  `Source.Model.ByteArrayOp.name_outside`).
* `byteArrayModuleCallRunAt`: **the claim of the certified bodies of a module with reads of a byte
  array**, whose bodies may call each other: every declaration of the module refines
  (`ModelCallRefinesAt` at `Source.Model.prims.withTable Source.Model.ByteArrayOp.table`). The calls
  of the table are `ByteArrayCall.byteArrayCallsRefineAt`; the knot is
  `ModelCallRefinesAt.of_bodies`.
* `ByteArrayCall.Externals`, `ByteArrayCall.defines_of_externals`: the definitions of a program at
  the C names of the reads are none or their external functions; with distinct definition names,
  every definition there is that function.
* `byteArrayCallRuntime`, `ByteArrayModuleCallRefines`, `byteArrayModuleCallRefines`: the runtime
  of the closed theorems `dispatcher program` extended by the calls of the five contracts
  (`ByteArrayCall.entries`) at a ghost,
  the claim there at every ghost of the route at `dispatcherIds`, and `byteArrayModuleCallRunAt`
  at it.
* `ByteArrayCallRefines`: that claim of one declaration, at the module `[declaration]`.
* `BodyProfile.byteArrayCall`: the profile of the dispatcher at `byteArrayCallRuntime program ghost`
  with the reads of a byte array in a program with distinct definition names
  (`BodyProfile.byteArrayCalls`), under which the body validator certifies the `let` of a read
  (`ByteArrayOp.checkCall`).
* `Closing.Input.CalleeEntryReady.byteArrayCallRefines`: **the claim of a certified body with reads
  of a byte array**, for every input whose callee entry is ready, in every program with distinct
  definition names whose definitions at the C names of the reads are none or their external
  functions, for a declaration whose name is no read.

## Scope

Every program, every module, every input, every ghost of the route and every entry world that meet
the premises: the theorems are not about one example. A read out of bounds of `lean_byte_array_fget`
is outside its contract and has no source step, so it is outside these theorems.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ByteArrayCall

/--
**The bodies of a module refine at the source model with the reads of a byte array.**

For every call relation `R` within the closed calls of `P` over `primitives` with the calls of
`Source.Model.ByteArrayOp.table` (`BodiesRefineAtEntries` at those primitives) at which the calls of
the table refine under `good` (`bytes`; `ByteArrayCall.byteArrayCallsRefineAt` under the byte array
tie), when `functions` maps no name of a read (`byteFunctions`): every run of the body of a
declaration of `P` refines under `good`. The body simulation is
`CalleeBodyReadyWith.framedLocatedRecursive_withinBytes` at the trivial predicate of the caller
worlds and no once cell; such a relation has no call of the `Array` table, of the table of the
exported `Nat` runtime functions or of an exact quotient, whose names are no names of a read
(`Source.Model.ByteArrayOp.name_outside`, `TableCallsRefineAt.of_closedCall`), and its calls of a
name of `functions` that no declaration of `P` has are calls of `primitives`
(`Source.Model.CallTable.call_of_withTable`).
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_withByteArrays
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
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (byteFunctions : ∀ op : Source.Model.ByteArrayOp, functions op.name = none)
    (bytes :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable Source.Model.ByteArrayOp.table).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ByteArrayOp.table good program runtime projectionIds P
            primitives directContext caller R) :
    BodiesRefineAtEntries good program runtime projectionIds P
      (primitives.withTable Source.Model.ByteArrayOp.table) functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    (primitives.withTable Source.Model.ByteArrayOp.table).call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ByteArrayOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have bound' := (bindParams_eq _ _ _).symm.trans bound
  have boundHeap : boundState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound').1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.framedLocatedRecursive_withinBytes checkedProgramInput
          baseContext_eq
          (fun _ _ _ _ _ called =>
            Source.closedCall_of_le
              (fun _ _ _ _ _ withBytes =>
                Or.elim withBytes (fun prim => Or.inl (Or.inl (Or.inl (Or.inl prim)))) Or.inr)
              (closedAt _ _ _ _ _ called))
          keeps (within := fun _ _ _ => True) refined.and_true
          (checked := checked)
          (entries.imp fun _ _ _ _ _ _ _ ran _ =>
            ran.imp fun _ run => run.of_good (fun _ _ _ holds => holds.1)
              fun _ _ _ holds => ⟨holds, trivial⟩)
          (TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table)
            (fun op _ _ _ _ withBytes =>
              Source.Model.CallTable.call_of_withTable (T := Source.Model.ByteArrayOp.table)
                (fun op' same => op'.name_outside.2.1
                  ((show op'.name = op.name from same) ▸
                    List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op)))
                withBytes)
            closedAt)
          (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
            (fun op _ _ _ _ withBytes =>
              Source.Model.CallTable.call_of_withTable (T := Source.Model.ByteArrayOp.table)
                (fun op' same => op'.name_outside.2.2.1
                  ((show op'.name = op.name from same) ▸
                    List.mem_map_of_mem (Source.Model.NatCallOp.mem_all op)))
                withBytes)
            closedAt)
          (TableCallsRefineAt.of_closedCall (T := Source.Model.ExactOp.table)
            (fun op _ _ _ _ withBytes =>
              Source.Model.CallTable.call_of_withTable (T := Source.Model.ByteArrayOp.table)
                (fun op' same => op'.name_outside.2.2.2.1 (by
                  rw [show op'.name = op.name from same]
                  cases op <;> simp))
                withBytes)
            closedAt)
          (bytes R closedAt _ _)
          (fun name _ _ _ _ _ found outside called =>
            Or.inl
              (Source.Model.CallTable.call_of_withTable (T := Source.Model.ByteArrayOp.table)
                (fun op same => by
                  change op.name = _ at same; subst same; rw [byteFunctions op] at found
                  cases found)
                (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called))))
          ready (lines _ member _ callee.value) callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
          (by intros; trivial))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound')
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound')
      (fun _ _ _ _ _ relation tied extension preserved =>
        keeps.heap (keeps.preserve tied relation extension preserved) boundHeap)
      execution fun _ _ tied => keeps.heap tied rfl

/-- The joint tie of the route: the MPZ tie `MpzTied ghost entry` and the byte array tie
`PayloadTie ByteArrayHeld`. -/
abbrev ByteArrayTied (ghost : MpzGhost) (entry : BlockAllocation) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  MpzTied ghost entry allocation state memory ∧ PayloadTie ByteArrayHeld allocation state memory

/--
**The claim of the certified bodies of a module with reads of a byte array.**

For a checked program assembled from `certified` (`checkedProgramInput`) whose definition at the
identifier of the C name of each read is its external function (`defines`), a runtime that
includes the contract of each read that the program defines at a ghost `ghost` of the route at
`entry` (`includes`), a module `P`
each of whose declarations has a ready callee over the top-half primitives with the partial
applications at the arities of `P` and the function map `functions` (`callees`) with a body that
passes `ContractLine.check excluded checked` (`lines`), and a function map that maps no name of a
modeled extern (`notExtern`) and no name of a read (`notByteArray`): every declaration of `P` whose
name `functions` maps to `function` refines its body under the joint tie `ByteArrayTied ghost
entry` at the source model with the calls of the table under the calls of `P`
(`ModelCallRefinesAt`). A body may call a declaration of `P`. The bodies are
`ReadyCallee.bodiesRefineAt_withByteArrays` at `MpzGhost.Framed.keeps` and `byteArrayTie_keeps`
(`TieKeeps.and`) and `ByteArrayCall.byteArrayCallsRefineAt`; the knot is
`ModelCallRefinesAt.of_bodies`.
-/
theorem byteArrayModuleCallRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {entry : BlockAllocation} [route : ghost.Route entry]
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (includes :
      ∀ (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ContractLayer.IncludesOf [Tactic.Certify.ByteArrayCall.entry op] runtime ghost)
    (defines :
      ∀ (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notByteArray : ∀ op : Source.Model.ByteArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ModelCallRefinesAt (ByteArrayTied ghost entry) program runtime projectionIds
      (Source.Model.prims.withTable Source.Model.ByteArrayOp.table) P function declaration code :=
  ModelCallRefinesAt.of_bodies
    (fun name _ _ _ _ call => by
      rcases call with prim | ⟨op, named, -⟩
      · exact notExtern name (Source.Model.Prim.mem_primNames prim)
      · exact named ▸ notByteArray op)
    (ReadyCallee.bodiesRefineAt_withByteArrays checkedProgramInput callees lines
      ((route.framed.keeps projectionIds entry).and (byteArrayTie_keeps projectionIds))
      notByteArray
      fun _ closed _ _ =>
        byteArrayCallsRefineAt (fun tied => tied.2) includes defines (fun _ _ _ _ _ none => none)
          closed)
    (fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped)
    member value mapped

/-- The definitions of `program` at the C names of the reads of a byte array: at every read `op`,
the function that `program` defines at the identifier of `op.symbol` (`functionAt`) is none or its
external function `ByteArrayCall.callee op`. -/
def _root_.CertiLean.Tactic.Certify.ByteArrayCall.Externals (program : CheckedProgram) : Prop :=
  ∀ op : Source.Model.ByteArrayOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- **The definitions at the C names of the reads of a byte array.** In every program with distinct
definition names (`nodup`) whose definitions at the C names of the reads are none or their external
functions (`externals`), every definition at the identifier of the C name of a read is its external
function: the premise `defines` of `ByteArrayCall.byteArrayCallsRefineAt`. -/
theorem _root_.CertiLean.Tactic.Certify.ByteArrayCall.defines_of_externals
    {program : CheckedProgram}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : Tactic.Certify.ByteArrayCall.Externals program)
    (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef)
    (identifier_eq : LP64ClightContext.context.identifier op.symbol = some identifier)
    (member : (identifier, .function fundef) ∈ program.input.definitions) :
    fundef = callee op := by
  obtain rfl := Option.some.inj identifier_eq.symm
  have found := functionAt_of_mem nodup member
  rcases externals op with absent | present
  · cases absent.symm.trans found
  · exact (Option.some.inj (present.symm.trans found)).symm

/-- The runtime of the closed theorems `dispatcher program` extended by the calls of the contracts
of the five reads (`ByteArrayCall.entries`) at the ghost `ghost` (`ContractLayer.Call`). -/
abbrev byteArrayCallRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (dispatcher program)
    (ContractLayer.Call Tactic.Certify.ByteArrayCall.entries ghost (dispatcher program))

/-- `ModelCallRefinesAt` at the source model with the reads of a byte array
(`Source.Model.prims.withTable Source.Model.ByteArrayOp.table`), under the joint tie
`ByteArrayTied ghost entry` at `byteArrayCallRuntime program ghost` and `dispatcherIds`, for every
ghost `ghost` of the route at every entry world `entry`: the claim of the declarations of a module
`P`. -/
def ByteArrayModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (ghost : MpzGhost) (entry : BlockAllocation), ghost.Route entry →
    ModelCallRefinesAt (ByteArrayTied ghost entry) program (byteArrayCallRuntime program ghost)
      dispatcherIds (Source.Model.prims.withTable Source.Model.ByteArrayOp.table) P function
      declaration code

/-- `byteArrayModuleCallRunAt` at the runtime of `ByteArrayModuleCallRefines` at every ghost of the
route, which includes the five contracts (`ContractLayer.includesOf_union`, the one of each read
by `ByteArrayCall.entry_mem`), when the program has
distinct definition names (`nodup`) and its definitions at the C names of the reads are none or
their external functions (`ByteArrayCall.Externals`, which gives `defines` by
`ByteArrayCall.defines_of_externals`): every declaration of the module refines its body
(`ByteArrayModuleCallRefines`). -/
theorem byteArrayModuleCallRefines
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ ghost : MpzGhost, ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program (byteArrayCallRuntime program ghost) dispatcherIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : Tactic.Certify.ByteArrayCall.Externals program)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notByteArray : ∀ op : Source.Model.ByteArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ByteArrayModuleCallRefines program P function declaration code := fun ghost _ route =>
  byteArrayModuleCallRunAt (route := route) checkedProgramInput (callees ghost) lines
    (fun op _ _ _ _ =>
      (ContractLayer.includesOf_union _ _ ghost).one _ (Tactic.Certify.ByteArrayCall.entry_mem op))
    (Tactic.Certify.ByteArrayCall.defines_of_externals nodup externals) notExtern notByteArray
    member value mapped

/-- `ByteArrayModuleCallRefines` at the module `[declaration]`: the claim of one declaration with
reads of a byte array. -/
def ByteArrayCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ByteArrayModuleCallRefines program [declaration] function declaration code

/-- The profile `BodyProfile.dispatcher program globals` at `byteArrayCallRuntime program ghost`
(`BodyProfile.contractOver` with the data layers of the dispatcher lifted,
`DataRuntimeIncludes.lift`), with the reads of a byte array in the program with the distinct
definition names `definitionNamesNodup` (`BodyProfile.byteArrayCalls`), so that the body validator
checks the `let` of a read (`ByteArrayOp.checkCall`). -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.byteArrayCall
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (byteArrayCallRuntime program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals ((dataRuntimeIncludes_dispatcher program).lift _) with
    byteArrayCalls := some ⟨definitionNamesNodup⟩ }

namespace Closing.Input

variable {input : Input}

/--
**The claim of a certified body with reads of a byte array.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a
program with distinct definition names (`nodup`) whose definitions at the C names of the reads are
none or their external functions (`externals`), and a declaration whose name is no read
(`notByteArray`): if at every ghost the body `input.code` is certified over the generated callee
of the declaration at `byteArrayCallRuntime input.program ghost` and `dispatcherIds` for the
top-half primitives with the partial applications at the arity of the declaration and the function
map `input.functions` (`CalleeBodyReady`), and passes `ContractLine.check excluded` for some list
`excluded`, then it refines under the joint tie at every ghost of the route at the source model
with the reads of a byte array (`ByteArrayCallRefines`, `ByteArrayModuleCallRefines` at the module
`[input.declaration]`). It is `byteArrayModuleCallRefines` at that module, whose function map
`input.functions` maps no name of a modeled extern (`CalleeEntryReady.notExtern`) and no name of
a read.
-/
theorem CalleeEntryReady.byteArrayCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : Tactic.Certify.ByteArrayCall.Externals input.program)
    (notByteArray :
      input.declaration.name ∉ Source.Model.ByteArrayOp.all.map Source.Model.ByteArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program
          (byteArrayCallRuntime input.program ghost) dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions
          (ready.callee body input.program (byteArrayCallRuntime input.program ghost))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    ByteArrayCallRefines input.program input.function input.declaration input.code := by
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  exact byteArrayModuleCallRefines (certified := input.programCertificate) rfl
    (fun ghost d member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨⟨ready.callee body input.program _, rfl, rfl, own, bodyReady ghost⟩⟩)
    (fun d member code value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line)
    nodup externals
    (fun name modeled =>
      ite_eq_right fun same : name = input.declaration.name => ready.notExtern (same ▸ modeled))
    (fun op => ite_eq_right fun same : op.name = input.declaration.name =>
      notByteArray (same ▸ List.mem_map_of_mem (Source.Model.ByteArrayOp.mem_all op)))
    (List.mem_singleton_self _) ready.value own

end Closing.Input

end CertiLean.EndToEnd
