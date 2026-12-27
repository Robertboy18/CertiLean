/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Header
public import CertiLean.EndToEnd.Closing.Module

/-!
# The contract route for a module with members

The contract route of `Contract/Closing.lean` closes the calls of one declaration
(`ContractCallRefines`, at the module `[declaration]`): a body that calls another declaration of
its module has no run of that call in the model `Source.Model.prims.closeCalls [declaration]`, so
it is not on that route. This file states the route for a module `P` of several declarations,
whose bodies may call each other:

* `CallsRefineAt.of_unnamed`: the typed calls of a relation whose calls name no declaration of
  the modules `P` and `Q` refine at `Q` over a function map `others` when they refine at `P` over a
  map `functions` that agrees with `others` at every called name: the argument and result types of
  `typedCalls` and `ModuleResultTyped` impose nothing at a name that no declaration has;
* `Closing.Input.contractModuleFunctions`: the Clight functions of the members of a module
  (`Closing.moduleFunctions`), and at the other names the function map of the contract route
  (`Closing.Input.contractFunctionsTied`);
* `Closing.Input.CalleeEntryReady.contractModulePrimitivesRefineAt`: the primitive calls of the
  contract route refine at the module of the members over that map, from the primitive calls at
  `[input.declaration]` (`CalleeEntryReady.contractPrimitivesRefineAt`) by
  `CallsRefineAt.of_unnamed`: a primitive call names a modeled extern (`Source.Model.Prim`), and
  no member is one;
* `EndToEnd.ContractModuleCallRefinesTied`: the claim of the route at a runtime interface and
  projection identifiers, `ContractCallRefinesTied` with the calls of the module `P` closed
  (`Source.Model.prims.closeCalls P`); `EndToEnd.ContractModuleCallRefines` at
  `dispatcher program` and `EndToEnd.HeaderContractModuleCallRefines` at the data runtime layers
  of the generated-main projection identifiers, which at `P = [declaration]` are
  `ContractCallRefines` and `HeaderContractCallRefines` by definition;
* `Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked`: the claim for every member
  whose body is certified over the module (`ReadyCallee` at every entry world and entry heap) and
  passes `ContractLine.check excluded []`, by `ReadyCallee.closedCallRunAt_mpzTied` at the ghost
  `MpzGhost.withWord entry entryHeap`; `contractModuleCallRefines_linked` at `dispatcher`. The
  contract module route of `certilean` (`Tactic.Certify.ContractModule`) states
  `ContractModuleCallRefines` by `contractModuleCallRefines_linked` and
  `HeaderContractModuleCallRefines` by `contractModuleCallRefinesTied_linked` at the data runtime
  layers of the generated-main projection identifiers (`DataRuntimeIncludes.dataRuntime`);
* `Closing.Input.contractModuleLines`: the premise `lines` of these theorems, over the bodies of
  the module, from the members' bodies and the readiness of each member (`values`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The typed calls of `calls` refine under `good` at the module `Q` over the function map `others`
when they refine under `good` at the module `P` over `functions`, no call of `calls` names a
declaration of `P` or of `Q` (`unnamed`), and `functions` maps every called name that `others`
maps to the same function (`restricts`): at a name that no declaration of a module has, its typed
calls (`ModuleArgumentsTyped`) are all the calls and its result type (`ModuleResultTyped`) holds
of every value. -/
theorem CallsRefineAt.of_unnamed
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P Q : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions others : Lean.Name → Option Clight.Function}
    {calls :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (unnamed :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (∀ d ∈ P, d.name ≠ name) ∧ ∀ d ∈ Q, d.name ≠ name)
    (restricts :
      ∀ name arguments state finalState result function,
        calls name arguments state finalState result → others name = some function →
          functions name = some function)
    (refined : CallsRefineAt good program runtime projectionIds P functions calls) :
    CallsRefineAt good program runtime projectionIds Q others calls := by
  intro name arguments state finalState result call function mapped
  obtain ⟨notP, notQ⟩ := unnamed name arguments state finalState result call.2
  obtain ⟨reads, run⟩ :=
    refined name arguments state finalState result
      ⟨fun d member named => absurd named (notP d member), call.2⟩ function
      (restricts name arguments state finalState result function call.2 mapped)
  exact ⟨reads, run.mono fun _ ⟨d, member, named⟩ => absurd named (notQ d member)⟩

end CertiLean.CompCert.V318.Concrete.Runtime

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

/--
`ContractCallRefinesTied` with the calls of the module `P` closed: the Clight function `function`
of the checked program `program` refines the impure LCNF body `code` of the declaration
`declaration` under the contracts over the runtime `runtime`, for every entry world `entry` and
entry heap `entryHeap`, in the model of the top-half primitives whose calls of a declaration of `P`
run its body (`Primitives.closeCalls P`): every terminating run of `code` entered with arguments of
the parameter types of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in
`bodyState` is a `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of
`function` in `clightModel program (ContractLayer.extend runtime (MpzGhost.withWord entry
entryHeap))` at the projection identifiers `projectionIds`, from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result type
of `declaration`. At `P = [declaration]` it is
`ContractCallRefinesTied program runtime projectionIds function declaration code` by definition. A
call of a declaration of `P` in `code` has the runs of that declaration's body, so the claim says
nothing less of such a call than of the rest of the body.
-/
def ContractModuleCallRefinesTied (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `ContractCallRefines` with the calls of the module `P` closed:
`ContractModuleCallRefinesTied program (dispatcher program) dispatcherIds P` (its body with
`contractRuntime program entry entryHeap`, which is `ContractLayer.extend (dispatcher program)
(MpzGhost.withWord entry entryHeap)` by definition): every terminating run of `code` in the model
with the calls of the module `P` closed is a `ClightCallRunAt (MpzTied (MpzGhost.withWord entry
entryHeap) entry)` of `function` in `clightModel program (contractRuntime program entry
entryHeap)` at the projection identifiers `dispatcherIds`. At `P = [declaration]` it is
`ContractCallRefines program function declaration code` by definition. -/
def ContractModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (contractRuntime program entry entryHeap) dispatcherIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `ContractModuleCallRefinesTied` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers: every terminating run of `code` in the model with the calls
of the module `P` closed is a `ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap)
entry)` of `function` in `clightModel program (headerContractRuntime program entry entryHeap)`. At
`P = [declaration]` it is `HeaderContractCallRefines program function declaration code` by
definition. -/
def HeaderContractModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractModuleCallRefinesTied program
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

namespace Closing

namespace Input

variable {input : Input}

variable (input) in
/-- The Clight functions of the members `members` of a module (`moduleFunctions`) and, at every
name that no member's declaration has, the function map of the contract route
`input.contractFunctionsTied links selection intSelected intIds`: the function map of
`CalleeEntryReady.contractModuleCallRefines_linked`. -/
def contractModuleFunctions (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers) :
    Name → Option Clight.Function :=
  fun name =>
    (moduleFunctions members name).or
      (input.contractFunctionsTied links selection intSelected intIds name)

/--
**The primitive calls of the contract route refine at a module of members under the
memory-reading invariant.**

The premises of `CalleeEntryReady.contractPrimitivesRefineAt` for an input `input` whose
`CalleeEntryReady` holds, and members `members` none of whose declarations is named by a modeled
extern (`notExtern`): the typed calls of the top-half primitives refine under `MpzTied ghost entry`
at `ContractLayer.extend runtime ghost`, `projectionIds`, the module
`members.map Input.declaration` and the function map
`input.contractModuleFunctions members links selection intSelected intIds`. A primitive call names
a modeled extern (`Source.Model.Prim.mem_primNames`), which `moduleFunctions members` does not map
(`moduleFunctions_eq_none_of_mem_primNames`) and which is neither the declaration of `input`
(`CalleeEntryReady.notExtern`) nor a member, so the calls at `[input.declaration]` refine at the
module (`CallsRefineAt.of_unnamed`).
-/
theorem CalleeEntryReady.contractModulePrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {entry : BlockAllocation} {ghost : MpzGhost} (framed : ghost.Framed)
    (intGhost : intSelected = true → ∃ entryHeap, ghost = MpzGhost.withWord entry entryHeap) :
    CallsRefineAt (MpzTied ghost entry) input.program (ContractLayer.extend runtime ghost)
      projectionIds (members.map Input.declaration)
      (input.contractModuleFunctions members links selection intSelected intIds)
      Source.Model.prims.call :=
  CallsRefineAt.or (functions := moduleFunctions members)
    (fun _ _ _ _ _ call _ mapped => by
      rw [moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames call.2)] at mapped
      cases mapped)
    ((ready.contractPrimitivesRefineAt links linked isScalar sliced intSliced framed
        intGhost).of_unnamed
      (fun _ _ _ _ _ call => by
        have primName := Source.Model.Prim.mem_primNames call
        refine ⟨fun d member named => ?_, fun d member named => ?_⟩
        · rw [List.mem_singleton] at member
          subst member
          exact ready.notExtern (by rw [named]; exact primName)
        · obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp member
          exact notExtern other otherMem (by rw [named]; exact primName))
      fun _ _ _ _ _ _ _ mapped => mapped)

/--
**The members of a module refine under the closed calls of the module and the contracts, linked
with header-row and conversion functions, the comparisons and `Int.ofNat`, over a runtime that
includes the `lean_is_scalar` layer (compiler IR → C refinement under the contract scope).**

For an input `input` whose `CalleeEntryReady` holds, the links, selections and slices of
`CalleeEntryReady.contractCallRefines_linked`, a runtime `runtime` that includes the
`lean_is_scalar` layer (`isScalar`) and projection identifiers `projectionIds`, and members
`members` (inputs whose programs and program certificates are those of `input`, as for inputs of
one evaluation) none of whose declarations is named by a modeled extern (`notExtern`): if for every
entry world and entry heap every declaration of the module `members.map Input.declaration` is a
`ReadyCallee` at `ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)`,
`projectionIds`, the top-half primitives with the partial applications at the arities of the
module and the function map `input.contractModuleFunctions members links selection intSelected
intIds` (`callees`), and every body of the module passes `ContractLine.check excluded []`
(`lines`: a body may call a member and `Int.ofNat`), then the Clight function `function` that the
map gives the name of a declaration `declaration` of the module with the body `code` refines it
under the closed calls of the module and the contracts (`ContractModuleCallRefinesTied`). It is
`ReadyCallee.closedCallRunAt_mpzTied` at the ghost `MpzGhost.withWord entry entryHeap`
(`MpzGhost.withWord_framed`), whose primitive calls are
`CalleeEntryReady.contractModulePrimitivesRefineAt`.
-/
theorem CalleeEntryReady.contractModuleCallRefinesTied_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          Nonempty
            (ReadyCallee input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection intSelected intIds) d))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection intSelected intIds declaration.name =
        some function) :
    ContractModuleCallRefinesTied input.program runtime projectionIds
      (members.map Input.declaration) function declaration code := by
  intro entry entryHeap
  exact ReadyCallee.closedCallRunAt_mpzTied (checked := []) (excluded := excluded) rfl
    (callees entry entryHeap) lines (MpzGhost.withWord_framed entry entryHeap)
    (primsCall_outside fun _ declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    (ready.contractModulePrimitivesRefineAt notExtern links linked isScalar sliced intSliced
      (MpzGhost.withWord_framed entry entryHeap) fun _ => ⟨entryHeap, rfl⟩)
    member value mapped

/--
**The members of a module refine under the closed calls of the module and the contracts, linked
with header-row and conversion functions, the comparisons and `Int.ofNat` (compiler IR → C refinement under the
contract scope).**

`CalleeEntryReady.contractModuleCallRefinesTied_linked` over the runtime of the closed theorems
`dispatcher input.program` at the projection identifiers `dispatcherIds`, whose `lean_is_scalar`
layer is `dataRuntimeIncludes_dispatcher`: if for every entry world and entry heap every
declaration of the module `members.map Input.declaration` is a `ReadyCallee` at `contractRuntime`
(`callees`) and every body of the module passes `ContractLine.check excluded []` (`lines`), then
the function that the map gives the name of a declaration of the module refines its body under the
closed calls of the module and the contracts (`ContractModuleCallRefines`).
-/
theorem CalleeEntryReady.contractModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          Nonempty
            (ReadyCallee input.programCertificate input.program
              (contractRuntime input.program entry entryHeap) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection intSelected intIds) d))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.check excluded [] code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection intSelected intIds declaration.name =
        some function) :
    ContractModuleCallRefines input.program (members.map Input.declaration) function declaration
      code :=
  ready.contractModuleCallRefinesTied_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced callees notExtern
    lines member value mapped

/-- The premise `lines` of `CalleeEntryReady.contractModuleCallRefinesTied_linked` and
`CalleeEntryReady.contractModuleCallRefines_linked` (the test `ContractLine.check excluded []`), and
of `CalleeEntryReady.countedContractModuleCallRefines_linked` (the test
`ContractLine.checkCounted excluded checked`), from the members' bodies: if every member's
declaration has the body `member.code` (`values`) and every such body passes the test `test`
(`lines`), then every body of the module `members.map Input.declaration` passes it. -/
theorem contractModuleLines {members : List Input} {test : Code .impure → Bool}
    (lines : ∀ member ∈ members, test member.code = true)
    (values : ∀ member ∈ members, member.declaration.value = .code member.code) :
    ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code → test code = true := by
  intro d declarationMem code value
  obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
  cases (values other otherMem).symm.trans value
  exact lines other otherMem

end Input

end Closing

end CertiLean.EndToEnd
