/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.Contract.ModuleEntries
public import CertiLean.EndToEnd.Certify.ArrayCallLet
public import CertiLean.EndToEnd.Closing.Callee

/-!
# The claim of a body with `Array` calls

The source model of the claims of the callee route, `Source.Model.prims.closeCalls`, has no call
of an `Array` extern: a body that calls one has no terminating run past the call, so a claim there
says nothing of the code after it. `ArrayCallRefinesAt` is the claim at the source model with the
`Array` calls, `Source.Model.prims.withArrayCalls.closeCalls [declaration]`: there a call of the
name of an operation of the table that is not the declaration is a step of the operation
(`Source.Model.call_withArrayCalls_prims`): `Array.mkEmpty` and `Array.emptyWithCapacity` allocate
an empty array of the capacity at a fresh address, `Array.push` appends in place to an array of
count one with a free slot, `Array.size` reads the size, `String.utf8ByteSize` reads the UTF-8
size of a string, `String.decEq` gives the `UInt8` 1 on two strings with the same bytes and 0
otherwise and `String.Pos.Raw.get` gives the `UInt32` code point of the character at a valid
position of a string or past its end; the run continues with that result
bound to the destination of the `let`. The model has no step of `Array.push` on a shared or full
array, so the claim says nothing of a run that needs the copy or the growth of `lean_array_push`. The C side is the run of the function under
the tie of the array route `GatedRouteTie (StringsDefined program) (ThunksDefined program)` (its
arrays, its strings when the program defines the C function of an operation on strings or of
`Thunk.get`, and its forced thunks only when the program defines `lean_thunk_get_own`), at a
runtime that includes the contracts of `arrayEntries`.

* `ArrayModuleCallRefinesAt`, `ArrayModuleCallRefines`: the claim of a declaration of a module `P`
  at the source model with the `Array` calls whose calls of the declarations of `P` run their
  bodies, at a runtime and projection naming, and at the runtime of the closed theorems
  `dispatcher program` extended by the calls of the contracts of `arrayEntries` at every ghost
  (`arrayRuntime`), at `dispatcherIds`.
* `ArrayCallRefinesAt`, `ArrayCallRefines`: the same claims of one declaration, at the module
  `[declaration]`.
* `ArrayCallRefinesAt.arrays`: in a program that defines no operation on strings the claim is a run
  under the array tie alone.
* `BodyProfile.array`: the profile of the dispatcher at `arrayRuntime program ghost` with the
  callees of the table at the definitions of the program (`ArrayCallees.ofNodup`), under which
  the body validator certifies the `arrayCall` lines.
* `ArrayCallees.Externals`, `ArrayCallees.Externals.defines`: the definitions of the program at
  the C names of the operations are none or their externals (`Tactic.Certify.ArrayCall.callee`);
  then they are the callees of the table (`defines`).
* `arrayModuleKnotRunAt`: the knot of a module with `Array` calls under any invariant of the
  memory: bodies that refine under it give runs of the functions under it, when the function map
  maps no primitive name.
* `arrayModuleKnotRunOn`: the same knot from the calls of a precondition
  (`BodiesRefineOnEntries`), with calls of the modeled externs that refine (`primitiveRuns`), the
  knot of the bodies of `DropsKeeps.dropsBodiesRefineOn`.
* `arrayModuleCallRunAt`, `arrayModuleCallRefines`: **the claim of the certified bodies of a module
  with `Array` calls**, whose bodies may call each other: every declaration of the module refines
  (`ArrayModuleCallRefinesAt`, `ArrayModuleCallRefines`).
* `Closing.Input.CalleeEntryReady.arrayCallRunAt`: **the claim of a certified body with `Array`
  calls.** For every input whose callee entry is ready, at every runtime that includes the
  contracts of `arrayEntries`, in every program whose definitions at the identifiers of the C
  names of the operations are their callees (`defines`, the premise of
  `GatedRouteTie.arrayCallsRefineAt`), for a declaration whose name is no operation of the table, a
  body certified over the generated callee at the primitives with the partial applications at the
  arity of the declaration (`CalleeBodyReady`) that passes `ContractLine.check` refines
  (`ArrayCallRefinesAt`). `Closing.Input.CalleeEntryReady.arrayCallRefines` is it at the runtime of
  `ArrayCallRefines` (`ContractLayer.includesOf_union`), with `ArrayCallees.Externals` for
  `defines`. Both are the module claims at `[input.declaration]`.

## Scope

Every input and every program that meets the premises: the theorems are not about one example.
The array route of the certify verdict concludes `ArrayCallRefines` by
`Closing.Input.CalleeEntryReady.arrayCallRefines`, at a body certified under `BodyProfile.array`
at every ghost, with `ArrayCallees.Externals` by kernel reduction.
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
open CertiLean.Tactic.Certify.ArrayCall (ArrayTie GatedRouteTie StringsDefined ThunksDefined
  arrayEntries)

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` with the calls of the module `P` closed at the source model with
the `Array` calls, under the tie of the array route, in the runtime interface `runtime` at the
projection identifiers `projectionIds`: in the model of the top-half primitives with the calls of
the `Array` table (`Primitives.withArrayCalls`) whose calls of the declarations of `P` run their
bodies (`Primitives.closeCalls P`), every terminating run of `code` entered with arguments of the
parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in
`bodyState` is a `ClightCallRunAt (GatedRouteTie (StringsDefined program) (ThunksDefined program))`
of `function`, from the
arguments of the parameters that are not void (`nonvoidEntries`), the arguments the C function
takes, from `state` to `Source.Model.leave state bodyState` with `result`, which has the generated
type of the result type of `declaration`: from every caller world whose array objects are tied to
memory, and its string objects too when `program` defines the C function of an operation on strings
or of `Thunk.get` (`StringsDefined`), and its forced thunk objects too when `program` defines
`lean_thunk_get_own` (`ThunksDefined`), to such a world. A program that defines string operations
but not `lean_thunk_get_own` constrains no forced thunk of the caller heap
(`GatedRouteTieAt.of_not_thunk`).
-/
def ArrayModuleCallRefinesAt [ObjectReading]
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
        .empty entryState code (.returned result bodyState) →
    ClightCallRunAt (GatedRouteTie (StringsDefined program) (ThunksDefined program)) program runtime
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`ArrayModuleCallRefinesAt` at the module `[declaration]`: the claim of one declaration, whose calls
of its own name run its body, at the source model with the `Array` calls
(`Source.Model.prims.withArrayCalls.closeCalls [declaration]`). In a program that defines no
operation on strings it is a run under the array tie alone (`ArrayCallRefinesAt.arrays`).
-/
def ArrayCallRefinesAt [ObjectReading] (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ArrayModuleCallRefinesAt program runtime projectionIds [declaration] function declaration code

/-- **An array-only program needs the array tie alone.** In a program that defines the C function
of no operation on strings (`¬ StringsDefined program`), `ArrayCallRefinesAt` gives a
`ClightCallRunAt ArrayTie`: from every caller world whose array objects are tied to memory,
whatever its strings, to such a world (`GatedRouteTie.of_not`). -/
theorem ArrayCallRefinesAt.arrays [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : ArrayCallRefinesAt program runtime projectionIds function declaration code)
    (none : ¬ StringsDefined program) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls [declaration]))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls [declaration]))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt ArrayTie program runtime projectionIds function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result := by
  rw [← CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.of_not (thunks := ThunksDefined program)
    none]
  exact refines

/-- The runtime of the closed theorems `dispatcher program` extended by the calls of the contracts
of `arrayEntries` at the ghost `ghost` (`ContractLayer.Call`). -/
abbrev arrayRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (dispatcher program) (ContractLayer.Call arrayEntries ghost (dispatcher program))

/-- `ArrayCallRefinesAt` at `arrayRuntime program ghost` for every ghost, at the projection
identifiers `dispatcherIds`. -/
def ArrayCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    ArrayCallRefinesAt program (arrayRuntime program ghost) dispatcherIds function declaration code

/-- `ArrayModuleCallRefinesAt` at `arrayRuntime program ghost` for every ghost, at the projection
identifiers `dispatcherIds`: the claim of the declarations of a module `P`. -/
def ArrayModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    ArrayModuleCallRefinesAt program (arrayRuntime program ghost) dispatcherIds P function
      declaration code

/-- The profile `BodyProfile.dispatcher program globals` at `arrayRuntime program ghost`
(`BodyProfile.contractOver` with the data layers of the dispatcher lifted,
`DataRuntimeIncludes.lift`), with the callees of the `Array` table of `program`
(`ArrayCallees.ofNodup`), so that its `arrayCall` node checks the calls of the table. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.array
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (arrayRuntime program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals ((dataRuntimeIncludes_dispatcher program).lift _) with
    arrayCallees := some (ArrayCallees.ofNodup program definitionNamesNodup) }

/-- The definitions of `callees` are the callees of the table: at every operation none or the
`EF_external` of its contract (`Tactic.Certify.ArrayCall.callee`). -/
structure _root_.CertiLean.CompCert.V318.Concrete.Runtime.ArrayCallees.Externals
    {program : CheckedProgram} (callees : ArrayCallees program) : Prop where
  mkEmpty : callees.fundef .mkEmpty = none ∨
    callees.fundef .mkEmpty = some (Tactic.Certify.ArrayCall.callee .mkEmpty)
  emptyWithCapacity : callees.fundef .emptyWithCapacity = none ∨
    callees.fundef .emptyWithCapacity = some (Tactic.Certify.ArrayCall.callee .emptyWithCapacity)
  push : callees.fundef .push = none ∨
    callees.fundef .push = some (Tactic.Certify.ArrayCall.callee .push)
  size : callees.fundef .size = none ∨
    callees.fundef .size = some (Tactic.Certify.ArrayCall.callee .size)
  utf8ByteSize : callees.fundef .utf8ByteSize = none ∨
    callees.fundef .utf8ByteSize = some (Tactic.Certify.ArrayCall.callee .utf8ByteSize)
  decEq : callees.fundef .decEq = none ∨
    callees.fundef .decEq = some (Tactic.Certify.ArrayCall.callee .decEq)
  utf8Get : callees.fundef .utf8Get = none ∨
    callees.fundef .utf8Get = some (Tactic.Certify.ArrayCall.callee .utf8Get)
  extract : callees.fundef .extract = none ∨
    callees.fundef .extract = some (Tactic.Certify.ArrayCall.callee .extract)
  rawExtract : callees.fundef .rawExtract = none ∨
    callees.fundef .rawExtract = some (Tactic.Certify.ArrayCall.callee .rawExtract)
  getBorrowed : callees.fundef .getBorrowed = none ∨
    callees.fundef .getBorrowed = some (Tactic.Certify.ArrayCall.callee .getBorrowed)
  set : callees.fundef .set = none ∨
    callees.fundef .set = some (Tactic.Certify.ArrayCall.callee .set)
  usize : callees.fundef .usize = none ∨
    callees.fundef .usize = some (Tactic.Certify.ArrayCall.callee .usize)
  ugetBorrowed : callees.fundef .ugetBorrowed = none ∨
    callees.fundef .ugetBorrowed = some (Tactic.Certify.ArrayCall.callee .ugetBorrowed)
  uset : callees.fundef .uset = none ∨
    callees.fundef .uset = some (Tactic.Certify.ArrayCall.callee .uset)
  getInternal : callees.fundef .getInternal = none ∨
    callees.fundef .getInternal = some (Tactic.Certify.ArrayCall.callee .getInternal)
  uget : callees.fundef .uget = none ∨
    callees.fundef .uget = some (Tactic.Certify.ArrayCall.callee .uget)
  utf8Next : callees.fundef .utf8Next = none ∨
    callees.fundef .utf8Next = some (Tactic.Certify.ArrayCall.callee .utf8Next)
  utf8Prev : callees.fundef .utf8Prev = none ∨
    callees.fundef .utf8Prev = some (Tactic.Certify.ArrayCall.callee .utf8Prev)
  replicate : callees.fundef .replicate = none ∨
    callees.fundef .replicate = some (Tactic.Certify.ArrayCall.callee .replicate)
  utf8Byte : callees.fundef .utf8Byte = none ∨
    callees.fundef .utf8Byte = some (Tactic.Certify.ArrayCall.callee .utf8Byte)
  decodeChar : callees.fundef .decodeChar = none ∨
    callees.fundef .decodeChar = some (Tactic.Certify.ArrayCall.callee .decodeChar)
  getBangBorrowed : callees.fundef .getBangBorrowed = none ∨
    callees.fundef .getBangBorrowed = some (Tactic.Certify.ArrayCall.callee .getBangBorrowed)
  getBang : callees.fundef .getBang = none ∨
    callees.fundef .getBang = some (Tactic.Certify.ArrayCall.callee .getBang)
  posNext : callees.fundef .posNext = none ∨
    callees.fundef .posNext = some (Tactic.Certify.ArrayCall.callee .posNext)
  atEnd : callees.fundef .atEnd = none ∨
    callees.fundef .atEnd = some (Tactic.Certify.ArrayCall.callee .atEnd)
  length : callees.fundef .length = none ∨
    callees.fundef .length = some (Tactic.Certify.ArrayCall.callee .length)
  rawNextFast : callees.fundef .rawNextFast = none ∨
    callees.fundef .rawNextFast = some (Tactic.Certify.ArrayCall.callee .rawNextFast)
  pop : callees.fundef .pop = none ∨
    callees.fundef .pop = some (Tactic.Certify.ArrayCall.callee .pop)
  swap : callees.fundef .swap = none ∨
    callees.fundef .swap = some (Tactic.Certify.ArrayCall.callee .swap)
  rawGetFast : callees.fundef .rawGetFast = none ∨
    callees.fundef .rawGetFast = some (Tactic.Certify.ArrayCall.callee .rawGetFast)
  thunkGet : callees.fundef .thunkGet = none ∨
    callees.fundef .thunkGet = some (Tactic.Certify.ArrayCall.callee .thunkGet)
  swapIfInBounds : callees.fundef .swapIfInBounds = none ∨
    callees.fundef .swapIfInBounds = some (Tactic.Certify.ArrayCall.callee .swapIfInBounds)
  memcmp : callees.fundef .memcmp = none ∨
    callees.fundef .memcmp = some (Tactic.Certify.ArrayCall.callee .memcmp)
  memcmpLt : callees.fundef .memcmpLt = none ∨
    callees.fundef .memcmpLt = some (Tactic.Certify.ArrayCall.callee .memcmpLt)
  memcmpCompare : callees.fundef .memcmpCompare = none ∨
    callees.fundef .memcmpCompare = some (Tactic.Certify.ArrayCall.callee .memcmpCompare)
  internalLength : callees.fundef .internalLength = none ∨
    callees.fundef .internalLength = some (Tactic.Certify.ArrayCall.callee .internalLength)
  internalGet : callees.fundef .internalGet = none ∨
    callees.fundef .internalGet = some (Tactic.Certify.ArrayCall.callee .internalGet)
  internalNext : callees.fundef .internalNext = none ∨
    callees.fundef .internalNext = some (Tactic.Certify.ArrayCall.callee .internalNext)
  internalAtEnd : callees.fundef .internalAtEnd = none ∨
    callees.fundef .internalAtEnd = some (Tactic.Certify.ArrayCall.callee .internalAtEnd)
  internalByte : callees.fundef .internalByte = none ∨
    callees.fundef .internalByte = some (Tactic.Certify.ArrayCall.callee .internalByte)
  internalExtract : callees.fundef .internalExtract = none ∨
    callees.fundef .internalExtract = some (Tactic.Certify.ArrayCall.callee .internalExtract)

/-- At the callees `ArrayCallees.ofNodup program _` that are the externals of the table, the
definitions of `program` at the identifiers of the C names of the operations are their callees: the
premise `defines` of `GatedRouteTie.arrayCallsRefineAt`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ArrayCallees.Externals.defines
    {program : CheckedProgram} {nodup : (program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup program nodup).Externals) :
    ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier op.symbol = some identifier →
        (identifier, .function fundef) ∈ program.input.definitions →
          fundef = Tactic.Certify.ArrayCall.callee op := by
  intro op identifier fundef resolution member
  have same : LP64ClightContext.sourceIdentifier op.symbol = identifier := Option.some.inj resolution
  subst same
  have found : (ArrayCallees.ofNodup program nodup).fundef op = some fundef :=
    functionAt_of_mem nodup member
  have defined : (ArrayCallees.ofNodup program nodup).fundef op = none ∨
      (ArrayCallees.ofNodup program nodup).fundef op =
        some (Tactic.Certify.ArrayCall.callee op) := by
    cases op
    · exact externals.mkEmpty
    · exact externals.emptyWithCapacity
    · exact externals.push
    · exact externals.size
    · exact externals.utf8ByteSize
    · exact externals.decEq
    · exact externals.utf8Get
    · exact externals.extract
    · exact externals.rawExtract
    · exact externals.getBorrowed
    · exact externals.set
    · exact externals.usize
    · exact externals.ugetBorrowed
    · exact externals.uset
    · exact externals.getInternal
    · exact externals.uget
    · exact externals.utf8Next
    · exact externals.utf8Prev
    · exact externals.replicate
    · exact externals.utf8Byte
    · exact externals.decodeChar
    · exact externals.getBangBorrowed
    · exact externals.getBang
    · exact externals.posNext
    · exact externals.atEnd
    · exact externals.length
    · exact externals.rawNextFast
    · exact externals.pop
    · exact externals.swap
    · exact externals.rawGetFast
    · exact externals.thunkGet
    · exact externals.swapIfInBounds
    · exact externals.memcmp
    · exact externals.memcmpLt
    · exact externals.memcmpCompare
    · exact externals.internalLength
    · exact externals.internalGet
    · exact externals.internalNext
    · exact externals.internalAtEnd
    · exact externals.internalByte
    · exact externals.internalExtract
  rcases defined with absent | present
  · cases absent.symm.trans found
  · exact (Option.some.inj (present.symm.trans found)).symm

/--
**The knot of a module with `Array` calls, under any invariant of the memory, from the calls of the
modeled externs.**

For a module `P` and a function map `functions` that maps no name of an operation of the `Array`
table (`notArray`): if the typed calls of the modeled externs refine under the invariant `good` from
the arguments that the C functions take (`primitiveRuns`), the bodies of `P` refine under `good` at
the primitives with the `Array` calls and the partial applications at the arities of `P` in both
argument forms (`BodiesRefineAtEntries`) and every function that `functions` maps a declaration of
`P` to has one parameter per parameter of the declaration that is not void (`length`), then for
every declaration of `P` with the body `code` whose name `functions` maps to `function`, every
terminating run of `code` at the source model with the `Array` calls whose calls of the
declarations of `P` run their bodies, entered with arguments of the parameter types, is a
`ClightCallRunAt good` of `function` from the arguments of the parameters that are not void
(`nonvoidEntries`). A call of a modeled extern refines by `primitiveRuns`, a call of the table
because `functions` maps none of its names; the knot is `callsRefineEntriesAt_closeCalls` at the
primitives with the `Array` calls. `primitiveRuns` holds with no run when `functions` maps no name
of a modeled extern (`arrayModuleKnotRunAt`), and over a map linked with the functions of `lean.h`
rows (`Header.callsRefineAt_externLinks`) when `good` survives a call that keeps every existing
block (`arrayModuleCallRunAt_linked`).
-/
theorem arrayModuleKnotRunWith
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineWith
        (fun name => EntriesRun (ClightCallRunAt good program runtime projectionIds) P name) P
        functions Source.Model.prims.call)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (bodies :
      BodiesRefineAtEntries good program runtime projectionIds P
        (Source.Model.prims.withArrayCalls.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt good program runtime projectionIds function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result := by
  have entries :=
    callsRefineEntriesAt_closeCalls (primitives := Source.Model.prims.withArrayCalls)
      (fun name arguments state finalState result call function called => by
        rcases call.2 with prim | ⟨op, named, -⟩
        · exact primitiveRuns name arguments state finalState result ⟨call.1, prim⟩ function
            called
        · change op.name = _ at named
          rw [← named, notArray op] at called
          cases called)
      length bodies
  have refined :=
    CallsRefineWith.ofEntries (run := ClightCallRunAt good program runtime projectionIds)
      (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
      length entries
  intro arguments state entryState result bodyState typed bound execution
  exact bodies (Source.Model.prims.withArrayCalls.closeCalls P).call
    (fun _ _ _ _ _ call => call) refined entries declaration member code value function mapped
    arguments
    state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withArrayCalls.withPartialApply (GlobalInfo.ofDecls P)))
      (Source.Model.prims.withArrayCalls.closeCalls P).call _ _ _).symm.trans bound)
    execution

/--
**The knot of a module with `Array` calls, under any invariant of the memory.**

`arrayModuleKnotRunWith` at a function map `functions` that maps no name of a modeled extern
(`notExtern`): no call of a modeled extern has a C function, so `primitiveRuns` holds with no run.
-/
theorem arrayModuleKnotRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (bodies :
      BodiesRefineAtEntries good program runtime projectionIds P
        (Source.Model.prims.withArrayCalls.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt good program runtime projectionIds function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result :=
  arrayModuleKnotRunWith
    (fun name _ _ _ _ call _ called => by
      rw [notExtern name (Source.Model.Prim.mem_primNames call.2)] at called
      cases called)
    notArray bodies length member value mapped

/--
**The knot of a module with `Array` calls from the calls of a precondition.**

`arrayModuleKnotRunAt` from the calls of a precondition `pre`: for a module `P` that declares no
name of a modeled extern (`notExtern`) and a function map `functions` that maps no name of an
operation of the `Array` table (`notArray`), if the typed calls of the modeled externs refine under
`good` from the calls of `pre` (`primitiveRuns`), the bodies of `P` refine under `good` from the
calls of `pre` at the primitives with the `Array` calls and the partial applications at the arities
of `P` in both argument forms (`BodiesRefineOnEntries`) and every function that `functions` maps a
declaration of `P` to has one parameter per parameter of the declaration that is not void
(`length`), then for
every declaration of `P` with the body `code` whose name `functions` maps to `function`, every
terminating run of `code` at the source model with the `Array` calls whose calls of the
declarations of `P` run their bodies, entered with arguments of the parameter types at which `pre`
holds, is a `ClightCallRunAt good` of `function` from the arguments of the parameters that are not
void (`nonvoidEntries`). The knot is `callsRefineEntriesOn_closeCalls` at the primitives with the
`Array` calls: a call of a modeled extern refines by `primitiveRuns` (`CallsRefineOn.entries`,
`primsCall_outside`), a call of the table because `functions` maps none of its names. When
`functions` maps no name of a modeled extern, `primitiveRuns` holds with no run. The bodies of a
module with checked drops at every tie with the laws of the drops are
`DropsKeeps.dropsBodiesRefineOn`.
-/
theorem arrayModuleKnotRunOn
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineOn pre good program runtime projectionIds P functions Source.Model.prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (bodies :
      BodiesRefineOnEntries pre good program runtime projectionIds P
        (Source.Model.prims.withArrayCalls.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      pre declaration.name arguments state →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt good program runtime projectionIds function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result := by
  exact closeModuleEntries (pre := pre) (primitives := Source.Model.prims.withArrayCalls)
      (fun name arguments state finalState result call function called => by
        rcases call.2 with prim | ⟨op, named, -⟩
        · exact primitiveRuns.entries (primsCall_outside notExtern) name arguments state
            finalState result ⟨call.1, prim⟩ function called
        · change op.name = _ at named
          rw [← named, notArray op] at called
          cases called)
      length bodies member value mapped

/--
**The claim of the certified bodies of a module with `Array` calls.**

For a checked program assembled from `certified` (`checkedProgramInput`) whose definitions at the
identifiers of the C names of the operations of the table are their callees (`defines`) and that
defines no owned read (`notOwned`), a runtime that includes the contracts of `arrayEntries` at a
ghost `ghost` (`includes`), a module `P` each of whose declarations has a ready callee over the
top-half primitives with the partial applications at the arities of `P` and the function map
`functions` (`callees`) with a body that passes `ContractLine.check excluded checked` (`lines`),
and a function map that maps no name of a modeled extern (`notExtern`) and no name of an operation
of the table (`notArray`): every declaration of `P` whose name `functions` maps to `function`
refines its body at the source model with the `Array` calls under the calls of `P`
(`ArrayModuleCallRefinesAt`). A body may call a declaration of `P`. The bodies are
`GatedRouteTie.bodiesRefineAt` at `thunks := ThunksDefined program`; the knot is
`arrayModuleKnotRunAt`.
-/
theorem arrayModuleCallRunAt [ObjectReading]
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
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
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined program)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ArrayModuleCallRefinesAt program runtime projectionIds P function declaration code :=
  arrayModuleKnotRunAt notExtern notArray
    (GatedRouteTie.bodiesRefineAt checkedProgramInput callees lines includes defines notOwned id)
    (fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped)
    member value mapped

/-- `arrayModuleCallRunAt` at the runtime of `ArrayModuleCallRefines` at every ghost, which
includes the contracts of `arrayEntries` (`ContractLayer.includesOf_union`), when the definitions
of the program at the operations are the externals of the table (`ArrayCallees.Externals`, which
gives `defines` by `ArrayCallees.Externals.defines`): every declaration of the module refines its
body (`ArrayModuleCallRefines`). -/
theorem arrayModuleCallRefines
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
          (ReadyCallee certified program (arrayRuntime program ghost) dispatcherIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {nodup : (program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup program nodup).Externals)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined program)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ArrayModuleCallRefines program P function declaration code := fun ghost =>
  arrayModuleCallRunAt checkedProgramInput (callees ghost) lines
    (ContractLayer.includesOf_union arrayEntries _ ghost) externals.defines notOwned notExtern
    notArray member value mapped

/--
**The claim of the certified bodies of a module with `Array` calls and `lean.h` links.**

`arrayModuleCallRunAt` over the function map `functions` linked with a list `links` of extern
names with Clight functions, each the body of a `lean.h` row or of a conversion of its name
(`Header.ExternLink`, `linked`), for a program whose runtime header has the literal certificate
`header`: let the callees of `P` be ready over the linked map
`fun name => (functions name).or (links.lookup name)` (`callees`), let `P` declare no name of a
modeled extern (`undeclared`), `functions` map none (`notExtern`) and neither `functions` nor
`links` map a name of an operation of the table (`notArray`, `notLinked`). Then every declaration
of `P` whose name the linked map takes to `function` refines its body at the source model with the
`Array` calls under the calls of `P` (`ArrayModuleCallRefinesAt`). A call of a linked extern runs
its `lean.h` body, which keeps every existing block, so it keeps the gated tie
(`Header.callsRefineAt_externLinks`, `TieKeeps.preserve` of `GatedRouteTie.keeps`); the knot is
`arrayModuleKnotRunWith`.
-/
theorem arrayModuleCallRunAt_linked [ObjectReading]
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {links : List (Name × Clight.Function)}
    (checkedProgramInput : program.input = certified.program)
    (header : Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
      runtimeHeader)
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            (fun name => (functions name).or (links.lookup name)) d))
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
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    (notLinked : ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : (functions declaration.name).or (links.lookup declaration.name) = some function) :
    ArrayModuleCallRefinesAt program runtime projectionIds P function declaration code :=
  arrayModuleKnotRunWith (good := GatedRouteTie (StringsDefined program) (ThunksDefined program))
    (CallsRefineWith.entries (primsCall_outside undeclared)
      (CallsRefineAt.or
        (fun name _ _ _ _ call _ called => by
          rw [notExtern name (Source.Model.Prim.mem_primNames call.2)] at called
          cases called)
        (Header.callsRefineAt_externLinks certified program checkedProgramInput header runtime
          projectionIds linked undeclared
          fun _ _ _ _ _ _ relation holds extension preservation =>
            (GatedRouteTie.keeps _ _ projectionIds).preserve holds relation extension
              preservation)))
    (fun op => by
      show (functions op.name).or (links.lookup op.name) = none
      rw [notArray op, notLinked op]
      rfl)
    (GatedRouteTie.bodiesRefineAt checkedProgramInput callees lines includes defines notOwned id)
    (fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped)
    member value mapped

namespace Closing.Input

variable {input : Input}

/-- The function map of an input whose `CalleeEntryReady` holds and whose declaration is no
operation of the `Array` table (`notArray`) maps no name of a modeled extern and no name of an
operation: the premises `notExtern` and `notArray` of `arrayModuleKnotRunAt` at the module
`[input.declaration]`. -/
theorem CalleeEntryReady.functions_unmapped (ready : input.CalleeEntryReady)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) :
    (∀ name ∈ Source.primNames, input.functions name = none) ∧
      ∀ op : Source.Model.ArrayOp, input.functions op.name = none :=
  ⟨fun name modeled =>
      ite_eq_right fun same : name = input.declaration.name => ready.notExtern (same ▸ modeled),
    fun op => ite_eq_right fun same : op.name = input.declaration.name =>
      notArray (same ▸ List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))⟩

/--
**The claim of a certified body with `Array` calls.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a
runtime `runtime` that includes the contracts of `arrayEntries` at a ghost `ghost` (`includes`),
a program whose definitions at the identifiers of the C names of the operations of the table are
their callees `callee op` (`defines`), and a declaration whose name is no name of an
operation of the table (`notArray`): if the body `input.code` is certified over the generated
callee of the declaration at `runtime` and `projectionIds` for the top-half primitives with the
partial applications at the arities of the declaration and the function map `input.functions`
(`CalleeBodyReady`), and passes `ContractLine.check excluded` for some list `excluded`, then it
refines at the source model with the `Array` calls under the tie of the array route
(`ArrayCallRefinesAt`).
It is `arrayModuleCallRunAt` at the module `[input.declaration]`, whose function map
`input.functions` meets `notExtern` and `notArray` (`CalleeEntryReady.functions_unmapped`).
-/
theorem CalleeEntryReady.arrayCallRunAt [ObjectReading]
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ input.program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.functions (ready.callee body input.program runtime) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program) :
    ArrayCallRefinesAt input.program runtime projectionIds input.function input.declaration
      input.code := by
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  exact arrayModuleCallRunAt (certified := input.programCertificate) rfl
    (fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨⟨ready.callee body input.program runtime, rfl, rfl, own, bodyReady⟩⟩)
    (fun d member code value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line)
    includes defines notOwned (ready.functions_unmapped notArray).1
    (ready.functions_unmapped notArray).2 (List.mem_singleton_self _) ready.value own

/-- `CalleeEntryReady.arrayCallRunAt` at the runtime of `ArrayCallRefines` at every ghost, which
includes the contracts of `arrayEntries` (`ContractLayer.includesOf_union`), when the definitions
of the program at the operations are the externals of the table (`ArrayCallees.Externals`, which
gives `defines` by `ArrayCallees.Externals.defines`): the body refines (`ArrayCallRefines`). -/
theorem CalleeEntryReady.arrayCallRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program (arrayRuntime input.program ghost)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (arrayRuntime input.program ghost))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program) :
    ArrayCallRefines input.program input.function input.declaration input.code := fun ghost =>
  ready.arrayCallRunAt body (ContractLayer.includesOf_union arrayEntries _ ghost) externals.defines
    notArray (bodyReady ghost) line notOwned

/-- A property of the code of the declaration holds at every code of a declaration of the module
`[input.declaration]`: the premise `lines` of the module claims at one declaration. -/
theorem CalleeEntryReady.singletonCode (ready : input.CalleeEntryReady)
    {holds : Code .impure → Prop} (line : holds input.code) :
    ∀ d ∈ [input.declaration], ∀ code, d.value = .code code → holds code := by
  intro d member code value
  rw [List.mem_singleton] at member
  subst member
  cases value.symm.trans ready.value
  exact line

/-- The names of the operations of the `Array` table are not in the list `links` when the
kernel's reduction of `List.all` over `Source.Model.ArrayOp.all` says so: the premise `notLinked`
of `arrayModuleCallRunAt_linked`. -/
theorem notLinked_of_all {links : List (Name × Clight.Function)}
    (notLinked :
      (Source.Model.ArrayOp.all.all fun op => (links.lookup op.name).isNone) = true)
    (op : Source.Model.ArrayOp) : links.lookup op.name = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp notLinked op (Source.Model.ArrayOp.mem_all op))

/-- **The claim of a body with `Array` calls and `lean.h` links.** `CalleeEntryReady.arrayCallRefines`
over the function map of the declaration linked with a list `links` of `lean.h` rows and
conversions (`Header.ExternLink`, `linked`) that names no operation of the table (`notLinked`,
decided by the kernel): the body certified over `input.linkedFunctions links` at every ghost
refines (`ArrayCallRefines`). It is `arrayModuleCallRunAt_linked` at the module
`[input.declaration]`, the literal header of the configuration of the input
(`Closing.Input.headerCertificates`) and the runtime of every ghost
(`ContractLayer.includesOf_union`, `ArrayCallees.Externals.defines`). -/
theorem CalleeEntryReady.arrayCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (notLinked :
      (Source.Model.ArrayOp.all.all fun op => (links.lookup op.name).isNone) = true)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program (arrayRuntime input.program ghost)
          dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (input.linkedFunctions links)
          (ready.callee body input.program (arrayRuntime input.program ghost)) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true)
    (notOwned : ¬ Tactic.Certify.ArrayCall.OwnedDefined input.program) :
    ArrayCallRefines input.program input.function input.declaration input.code := fun ghost => by
  obtain ⟨header⟩ := input.headerCertificates.2
  have own := input.linkedFunctions_declaration links
  exact arrayModuleCallRunAt_linked (certified := input.programCertificate)
    (functions := input.functions) rfl header linked
    (List.forall_mem_singleton.mpr
      ⟨⟨ready.callee body input.program (arrayRuntime input.program ghost), rfl, rfl, own,
        bodyReady ghost⟩⟩) (ready.singletonCode line)
    (ContractLayer.includesOf_union arrayEntries _ ghost) externals.defines notOwned
    ready.undeclared (ready.functions_unmapped notArray).1 (ready.functions_unmapped notArray).2
    (notLinked_of_all notLinked) (List.mem_singleton_self _) ready.value own

end Closing.Input

end CertiLean.EndToEnd
