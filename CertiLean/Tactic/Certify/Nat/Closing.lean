/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.Callees
public import CertiLean.EndToEnd.Certify.ArrayClosing

/-!
# The claim of a body with calls of the exported `Nat` runtime functions

The source model of the claims of the callee route, `Source.Model.prims.closeCalls`, has no call
of `Nat.shiftLeft`, whose C function `lean_nat_shiftl` (a `static inline` wrapper of `lean.h` over
the exported runtime function `lean_nat_big_shiftl`, not a header row) the checked program calls as
an external: a body that
calls it has no terminating run past the call, so a claim there says nothing of the code after it.
The claim of this module is at the source model with the calls of the table of the exported `Nat`
runtime functions, `Source.Model.prims.withNatCalls.closeCalls P`: there a call of the name of an
operation of the table that no declaration of `P` has is a step of the operation
(`Source.Model.call_withNatCalls_prims`), and the run continues with its result bound to the
destination of the `let`. The C side is the run of the function under the MPZ tie
`MpzTied ghost entry` at a ghost of the route (`MpzGhost.Route`), at a runtime that includes the
contracts of `Contract.NatCall.family`.

* `ModelCallRefinesAt`: the claim of a declaration of a module `P` under an invariant `good` of
  the memory at the source model of any primitives whose calls of the declarations of `P` run
  their bodies (`Primitives.closeCalls P`).
* `ModelCallRefinesAt.of_bodies`: **the knot of a module, under any invariant of the memory and
  at any primitives**: bodies that refine under it give the claim of every declaration of the
  module, when the function map maps no name that has a call in the primitives.
* `natCallRuntime`, `NatModuleCallRefines`: the runtime of the closed theorems
  `dispatcher program` extended by the calls of the contracts of `Contract.NatCall.family`, and
  the claim there at every ghost of the route, at `dispatcherIds`.
* `natModuleCallRunAt`, `natModuleCallRefines`: **the claim of the certified bodies of a module
  with calls of the table**, whose bodies may call each other: every declaration of the module
  refines (`ModelCallRefinesAt` at `Source.Model.prims.withNatCalls`, `NatModuleCallRefines`).
  The bodies are `ReadyCallee.bodiesRefineAt_withNatCalls`, whose calls of the table are
  `NatExternal.natCallsRefineAt`; the knot is `ModelCallRefinesAt.of_bodies`.
* `NatCallRefines`: that claim of one declaration, at the module `[declaration]`.
* `BodyProfile.natCall`: the profile of the dispatcher at `natCallRuntime program ghost` with the
  calls of the table in a program with distinct definition names (`BodyProfile.natCalls`), under
  which the body validator certifies the `let` of a call of the table (`NatCallOp.checkCall`).
* `Closing.Input.CalleeEntryReady.natCallRefines`: **the claim of a certified body with calls of
  the table.** For every input whose callee entry is ready, in every program with distinct
  definition names whose definitions at the C names of the table are none or the externals of
  their contracts (`NatExternal.Externals`), for a declaration whose name is no operation of the
  table, a body certified at every ghost over the generated callee at `natCallRuntime` and the
  primitives with the partial applications at the arity of the declaration (`CalleeBodyReady`)
  that passes `ContractLine.check` refines (`NatCallRefines`).

## Scope

Every program, every module, every input and every ghost of the route that meet the premises:
the theorems are not about one example. A body certifies a call of the table with the constructor
`BodyReadyWith.natCall`, which the body validator gives under `BodyProfile.natCall`.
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
open CertiLean.Tactic.Header

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body `code`
of the declaration `declaration` under the invariant `good` of the memory with the calls of the
module `P` closed at the source model of the primitives `primitives`, in the runtime interface
`runtime` at the projection identifiers `projectionIds`: in the model of `primitives` whose calls
of the declarations of `P` run their bodies (`Primitives.closeCalls P`), every terminating run of
`code` entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRunAt good` of `function`,
from the arguments of the parameters that are not void (`nonvoidEntries`), the arguments the C
function takes, from `state` to `Source.Model.leave state bodyState` with `result`, which has the
generated type of the result type of `declaration`.
-/
def ModelCallRefinesAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt good program runtime projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/--
**The knot of a module, under any invariant of the memory and at any primitives.**

For a module `P`, primitives `primitives` and a function map `functions` that maps no name with
a call in `primitives` (`unmapped`): if the bodies of `P` refine under the invariant `good` at
`primitives` with the partial applications at the arities of `P` in both argument forms
(`BodiesRefineAtEntries`) and every function that `functions` maps a declaration of `P` to has one
parameter per parameter of the declaration that is not void (`length`), then every declaration of
`P` with the body `code` whose name `functions` maps to `function` refines at the source model of
`primitives` under the calls of `P` (`ModelCallRefinesAt`). The calls of `primitives` refine
because `functions` maps none of their names; the knot is `callsRefineEntriesAt_closeCalls`.
-/
theorem ModelCallRefinesAt.of_bodies
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (unmapped :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → functions name = none)
    (bodies :
      BodiesRefineAtEntries good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ModelCallRefinesAt good program runtime projectionIds primitives P function declaration
      code := by
  have entries :=
    callsRefineEntriesAt_closeCalls (primitives := primitives)
      (fun _ _ _ _ _ call _ called => by
        rw [unmapped _ _ _ _ _ call.2] at called
        cases called)
      length bodies
  have refined :=
    CallsRefineWith.ofEntries (run := ClightCallRunAt good program runtime projectionIds)
      (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
      length entries
  intro arguments state entryState result bodyState typed bound execution
  exact bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call) refined entries
    declaration member code value function mapped arguments state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (primitives.closeCalls P).call _ _ _).symm.trans bound)
    execution

/-- The runtime of the closed theorems `dispatcher program` extended by the calls of the contracts
of `Contract.NatCall.family` at the ghost `ghost` (`ContractLayer.Call`). -/
abbrev natCallRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (dispatcher program)
    (ContractLayer.Call Contract.NatCall.family.entries ghost (dispatcher program))

/-- `ModelCallRefinesAt` at the source model with the calls of the table of the exported `Nat`
runtime functions (`Source.Model.prims.withNatCalls`), under the MPZ tie `MpzTied ghost entry`
at `natCallRuntime program ghost` and `dispatcherIds`, for every ghost `ghost` of the route at
every entry world `entry`: the claim of the declarations of a module `P`. -/
def NatModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (ghost : MpzGhost) (entry : BlockAllocation), ghost.Route entry →
    ModelCallRefinesAt (MpzTied ghost entry) program (natCallRuntime program ghost) dispatcherIds
      Source.Model.prims.withNatCalls P function declaration code

/--
**The claim of the certified bodies of a module with calls of the exported `Nat` runtime
functions.**

For a checked program assembled from `certified` (`checkedProgramInput`) whose definition at the
identifier of the C name of every operation of the table is an `EF_external` of its contract
(`defines`), a runtime that includes the contracts of `Contract.NatCall.family` at a ghost
`ghost` of the route at `entry` (`includes`), a module `P` each of whose declarations has a ready
callee over the top-half primitives with the partial applications at the arities of `P` and the
function map `functions` (`callees`) with a body that passes `ContractLine.check excluded checked`
(`lines`), and a function map that maps no name of a modeled extern (`notExtern`) and no name of
an operation of the table (`notNat`): every declaration of `P` whose name `functions` maps to
`function` refines its body under `MpzTied ghost entry` at the source model with the calls of the
table under the calls of `P` (`ModelCallRefinesAt`). A body may call a declaration of `P`. The
bodies are `ReadyCallee.bodiesRefineAt_withNatCalls` at `MpzGhost.Framed.keeps` and
`NatExternal.natCallsRefineAt`; the knot is `ModelCallRefinesAt.of_bodies`.
-/
theorem natModuleCallRunAt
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
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external parameterTypes
                resultType convention)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notNat : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ModelCallRefinesAt (MpzTied ghost entry) program runtime projectionIds
      Source.Model.prims.withNatCalls P function declaration code :=
  ModelCallRefinesAt.of_bodies
    (fun name _ _ _ _ call => by
      rcases call with prim | ⟨op, named, -⟩
      · exact notExtern name (Source.Model.Prim.mem_primNames prim)
      · exact named ▸ notNat op)
    (ReadyCallee.bodiesRefineAt_withNatCalls checkedProgramInput callees lines
      (route.framed.keeps projectionIds entry) notNat fun _ closed _ _ =>
        NatExternal.natCallsRefineAt NatExternal.CallInvariant.mpzTied includes defines closed)
    (fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped)
    member value mapped

/-- `natModuleCallRunAt` at the runtime of `NatModuleCallRefines` at every ghost of the route,
which includes the contracts of `Contract.NatCall.family` (`ContractLayer.includesOf_union`),
when the program has distinct definition names (`nodup`) and its definitions at the C names of
the table are none or the externals of their contracts (`NatExternal.Externals`, which gives
`defines` by `NatExternal.defines_of_externals`): every declaration of the module refines its body
(`NatModuleCallRefines`). -/
theorem natModuleCallRefines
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
          (ReadyCallee certified program (natCallRuntime program ghost) dispatcherIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals program)
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (notNat : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    NatModuleCallRefines program P function declaration code := fun ghost _ route =>
  natModuleCallRunAt (route := route) checkedProgramInput (callees ghost) lines
    (ContractLayer.includesOf_union Contract.NatCall.family.entries _ ghost)
    (NatExternal.defines_of_externals nodup externals) notExtern notNat member value mapped

/-- `NatModuleCallRefines` at the module `[declaration]`: the claim of one declaration with calls
of the exported `Nat` runtime functions. -/
def NatCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  NatModuleCallRefines program [declaration] function declaration code

/-- The profile `BodyProfile.dispatcher program globals` at `natCallRuntime program ghost`
(`BodyProfile.contractOver` with the data layers of the dispatcher lifted,
`DataRuntimeIncludes.lift`), with the calls of the table of the exported `Nat` runtime functions
in the program with the distinct definition names `definitionNamesNodup`
(`BodyProfile.natCalls`), so that its `arrayCall` node checks the calls of the table
(`NatCallOp.checkCall`). -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.natCall
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (natCallRuntime program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals ((dataRuntimeIncludes_dispatcher program).lift _) with
    natCalls := some (.all definitionNamesNodup) }

namespace Closing.Input

variable {input : Input}

/--
**The claim of a certified body with calls of the exported `Nat` runtime functions.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a
program with distinct definition names (`nodup`) whose definitions at the C names of the
operations of the table are none or the externals of their contracts (`externals`), and a
declaration whose name is no name of an operation of the table (`notNat`): if at every ghost the
body `input.code` is certified over the generated callee of the declaration at
`natCallRuntime input.program ghost` and `dispatcherIds` for the top-half primitives with the
partial applications at the arity of the declaration and the function map `input.functions`
(`CalleeBodyReady`), and passes `ContractLine.check excluded` for some list `excluded`, then it
refines under the MPZ tie at every ghost of the route at the source model with the calls of the
table (`NatCallRefines`, `NatModuleCallRefines` at the module `[input.declaration]`).
It is `natModuleCallRefines` at that module, whose function map `input.functions` maps no name of
a modeled extern (`CalleeEntryReady.notExtern`) and no name of an operation of the table.
-/
theorem CalleeEntryReady.natCallRefines (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (notNat :
      input.declaration.name ∉ Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program
          (natCallRuntime input.program ghost) dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions (ready.callee body input.program (natCallRuntime input.program ghost))
          input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    NatCallRefines input.program input.function input.declaration input.code := by
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  exact natModuleCallRefines (certified := input.programCertificate) rfl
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
      notNat (same ▸ List.mem_map_of_mem (Source.Model.NatCallOp.mem_all op)))
    (List.mem_singleton_self _) ready.value own

end Closing.Input

end CertiLean.EndToEnd
