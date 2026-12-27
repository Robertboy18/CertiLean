/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Closing
public import CertiLean.Contract.Module

/-!
# The contract route with count steps for a module with members

The contract route with count steps (`EndToEnd.CountedContractCallRefines`) closes the calls of
one declaration whose body increments the objects it returns; the contract module route
(`EndToEnd.ContractModuleCallRefines`) closes the calls of a module whose bodies have no count
step. This file joins them: the members of a module, each certified at `counted = true` and
passing `ContractLine.checkCounted`, refine under the counts and the tie with the calls of the
module closed.

* `EndToEnd.CountedContractModuleCallRefinesOver`: the claim over a runtime that may depend on the
  ghost; `EndToEnd.CountedContractModuleCallRefines` is it at `dispatcher`,
  `EndToEnd.HeaderCountedContractModuleCallRefines` at the data runtime layers of the
  inline-closure header.
* `Closing.Input.countedModuleCallRefinesOver`: the claim for every runtime and function map whose
  primitive calls refine under the counts and the tie; the bodies are
  `MpzGhost.Framed.countedBodiesRefineAt`, the knot `callsRefineEntriesAt_closeCalls`.
* `Closing.Input.CalleeEntryReady.countedContractModuleCallRefinesTied_linked`: it at every
  runtime with the `lean_is_scalar` layer, with the primitive calls
  `Closing.Input.CalleeEntryReady.countedModulePrimitivesRefineAt`, the case at the tie of
  `Closing.Input.CalleeEntryReady.countedModulePrimitivesRefineAt_of` (every invariant that the
  calls keep); `Closing.Input.CalleeEntryReady.countedContractModuleCallRefines_linked` at
  `dispatcher`.

It holds for every program.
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/--
The claim of the contract module route under the counts over a runtime `base ghost` that may
depend on the ghost: the Clight function `function` of the checked program `program` refines the
body `code` of the declaration `declaration` of the module `P` with the calls of `P` closed, for
every entry world `entry` and entry heap `entryHeap`: every terminating run of `code` in the model
whose calls of a declaration of `P` run its body, entered with arguments of the parameter types of
`declaration` bound in the frame `Source.Model.enter state`, to `result` in `bodyState`, is a
`ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))` of `function`
in `clightModel program (ContractLayer.extend (base ghost) ghost)` at the ghost
`ghost = MpzGhost.withWord entry entryHeap` and the projection identifiers `projectionIds`, from
`state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of the
result type of `declaration`. It is `ContractModuleCallRefinesOver` with the counts of every heap
object (`CountsReady 0`) beside the tie.
-/
def CountedContractModuleCallRefinesOver (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/--
`ContractModuleCallRefines` under the counts: `CountedContractModuleCallRefinesOver` at the
runtime of the closed theorems `dispatcher program` and `dispatcherIds`, so its runs are at
`contractRuntime program entry entryHeap`. At `P = [declaration]` it is
`CountedContractCallRefines` by definition.
-/
def CountedContractModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedContractModuleCallRefinesOver (fun _ => dispatcher program) program dispatcherIds P
    function declaration code

/-- `HeaderContractModuleCallRefines` under the counts: `CountedContractModuleCallRefinesOver` at
the data runtime layers over `dispatcherBase` at the generated-main projection identifiers, so its
runs are at `headerContractRuntime program entry entryHeap`. -/
def HeaderCountedContractModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedContractModuleCallRefinesOver
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    program Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

namespace Closing

namespace Input

variable {input : Input}

/-- The primitive calls of the contract route without `Int.ofNat` refine under
`WithCounts headroom good` at a module of members none of whose declarations is named by a modeled
extern (`notExtern`) and every runtime with the contracts of the registry at `ghost` (`contracts`),
for every predicate `good` with the laws `tied` and `preserve` of
`CalleeEntryReady.countedPrimitivesRefineAt_of`: that theorem at the module, as
`CalleeEntryReady.contractModulePrimitivesRefineAt` (a primitive call names a modeled extern,
which no member is). -/
theorem CalleeEntryReady.countedModulePrimitivesRefineAt_of (ready : input.CalleeEntryReady)
    {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.Includes runtime ghost)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (tied :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → memory.PreservesExistingBlocks laterMemory →
            ghost.Ties allocation state.heap laterMemory)
    (preserve :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        good allocation state memory →
          AllocationStateRelation projectionIds reserved allocation state memory →
            allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
              good laterAllocation state laterMemory) :
    CallsRefineAt (WithCounts headroom good) input.program runtime projectionIds
      (members.map Input.declaration)
      (input.contractModuleFunctions members links selection false intIds)
      Source.Model.prims.call :=
  CallsRefineAt.or (functions := moduleFunctions members)
    (fun _ _ _ _ _ call _ mapped => by
      rw [moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames call.2)] at mapped
      cases mapped)
    ((ready.countedPrimitivesRefineAt_of links linked isScalar contracts sliced tied
        preserve).of_unnamed
      (fun _ _ _ _ _ call => by
        have primName := Source.Model.Prim.mem_primNames call
        refine ⟨fun d member named => ?_, fun d member named => ?_⟩
        · rw [List.mem_singleton] at member
          subst member
          exact ready.notExtern (by rw [named]; exact primName)
        · obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp member
          exact notExtern other otherMem (by rw [named]; exact primName))
      fun _ _ _ _ _ _ _ mapped => mapped)

/-- The primitive calls of the contract route without `Int.ofNat` refine under the counts and the
tie at a module of members none of whose declarations is named by a modeled extern
(`notExtern`): `CalleeEntryReady.countedModulePrimitivesRefineAt_of` with the tie of
`MpzTied.of_preservesExistingBlocks` and the law `TieKeeps.preserve` of the frame law, as in
`CalleeEntryReady.countedPrimitivesRefineAt`. -/
theorem CalleeEntryReady.countedModulePrimitivesRefineAt (ready : input.CalleeEntryReady)
    {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {entry : BlockAllocation} {ghost : MpzGhost}
    (framed : ghost.Framed) :
    CallsRefineAt (WithCounts 0 (MpzTied ghost entry)) input.program
      (ContractLayer.extend runtime ghost) projectionIds (members.map Input.declaration)
      (input.contractModuleFunctions members links selection false intIds)
      Source.Model.prims.call :=
  ready.countedModulePrimitivesRefineAt_of notExtern links linked (isScalar.lift _)
    (ContractLayer.includes_extend _ _) sliced
    (fun _ _ _ _ _ relation tiedNow preserved =>
      (MpzTied.of_preservesExistingBlocks framed relation tiedNow (BlockAllocation.Extends.refl _)
        preserved).2)
    (framed.keeps projectionIds entry).preserve

/-- A member of a module certified at `counted = true` gives the premise `callees` of the module
claims at its declaration: the callee `CalleeEntryReady.calleeWith` of the input, as in
`CalleeEntryReady.readyCallee`, whose body is certified at `counted = true` and at any `tails`
and `drops` (`bodyReady`) over a function map that maps the declaration to the function of the
input (`lookup`). -/
theorem CalleeEntryReady.countedCalleeWith (ready : input.CalleeEntryReady)
    (body : input.CalleeBody)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    {tails drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) true [] []
        tails drops input.code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions callee true [] [] tails drops callee.code :=
  ⟨ready.calleeWith body program runtime partialApplicationsReady, rfl, rfl, lookup, bodyReady⟩

/-- A member of a module certified at `counted = true` gives the premise `callees` of
`CalleeEntryReady.countedContractModuleCallRefines_linked` at its declaration: the callee
`CalleeEntryReady.calleeWith` of the input, as in `CalleeEntryReady.readyCallee`, whose body is
certified at `counted = true` and at any `drops` (`bodyReady`; at `drops = true` the premise of
`countedDropsModuleCallRefinesOver`) over a function map that maps the declaration to the
function of the input (`lookup`): `CalleeEntryReady.countedCalleeWith` at `tails = false`. -/
theorem CalleeEntryReady.countedCallee (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) true [] []
        false drops input.code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions callee true [] [] false drops callee.code :=
  ready.countedCalleeWith body partialApplicationsReady lookup bodyReady

/--
**The members of a module with count steps refine under the closed calls of the module and the
counts, over every runtime and function map whose primitive calls refine.**

For an input `input`, a runtime `base ghost` that may depend on the ghost, projection identifiers
`projectionIds`, a module `P` and a function map `functions`: if at the ghost
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap the typed primitive calls
refine under `WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)` over `functions`
(`primitives`) and every declaration of `P` has a generated callee whose body is certified at
`counted = true` over `functions` (`callees`), and every body of `P` passes
`ContractLine.checkCounted excluded checked` (`lines`), and no declaration of `P` has the name of
a modeled extern (`undeclared`), then the function that `functions` gives the name of a declaration
of `P` refines its body (`CountedContractModuleCallRefinesOver`). The bodies are
`MpzGhost.Framed.countedBodiesRefineAt` at the ghost `MpzGhost.withWord entry entryHeap`, the knot
`callsRefineEntriesAt_closeCalls`.
-/
theorem countedModuleCallRefinesOver {base : MpzGhost → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
          input.program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))
          projectionIds P functions Source.Model.prims.call)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program
              (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
                (MpzGhost.withWord entry entryHeap)) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] callee.code)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedContractModuleCallRefinesOver base input.program projectionIds P function declaration
      code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound execution
  have bodies := (MpzGhost.withWord_framed entry entryHeap).countedBodiesRefineAt
    (entry := entry) rfl (callees entry entryHeap) lines
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length := by
    intro d member function mapped
    obtain ⟨callee, rfl, -, lookup, -⟩ := callees entry entryHeap d member
    cases Option.some.inj (lookup.symm.trans mapped)
    exact callee.parameters_length
  have entries := callsRefineEntriesAt_closeCalls
    (CallsRefineWith.entries
      (run := ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
        input.program
        (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds)
      (fun name _ _ _ _ call d member named =>
        undeclared d member (named ▸ Source.Model.Prim.mem_primNames call))
      (primitives entry entryHeap))
    length bodies
  exact ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound)
    (length declaration member function mapped)
    (bodies (Source.Model.prims.closeCalls P).call
      (fun _ _ _ _ _ call => call)
      (CallsRefineWith.ofEntries
        (run := ClightCallRunAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry))
          input.program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap)) projectionIds)
        (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
        length entries)
      entries declaration member code value function mapped arguments state entryState result
        bodyState
      typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
        (Source.Model.prims.closeCalls P).call _ _ _).symm.trans bound)
      execution)

/--
**The members of a module with count steps refine under the closed calls of the module, the
counts and the contracts, over a runtime that includes the `lean_is_scalar` layer (compiler IR → C refinement
under the contract scope).**

For an input whose `CalleeEntryReady` holds, the links and selection of
`CalleeEntryReady.countedContractCallRefines_linked`, a runtime `runtime` that includes the
`lean_is_scalar` layer (`isScalar`), projection identifiers `projectionIds`, and members none of
whose declarations is named by a modeled extern (`notExtern`): if for every entry world and entry
heap every declaration of the module has a generated callee whose body is certified at
`counted = true` over the function map `input.contractModuleFunctions members links selection
false intIds` at `ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)` (`callees`),
and every body of the module passes `ContractLine.checkCounted excluded checked` (`lines`), then
the function that the map gives the name of a declaration of the module refines its body
(`CountedContractModuleCallRefinesOver (fun _ => runtime)`). It is `countedModuleCallRefinesOver`
with the primitive calls `CalleeEntryReady.countedModulePrimitivesRefineAt`.
-/
theorem CalleeEntryReady.countedContractModuleCallRefinesTied_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap)) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    CountedContractModuleCallRefinesOver (fun _ => runtime) input.program projectionIds
      (members.map Input.declaration) function declaration code :=
  countedModuleCallRefinesOver
    (fun entry entryHeap => ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap))
    callees (fun _ declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem)
    lines member value mapped

/-- **`CountedContractModuleCallRefines` (compiler IR → C refinement under the contract scope).**
`CalleeEntryReady.countedContractModuleCallRefinesTied_linked` at the runtime of the closed
theorems `dispatcher input.program`, whose `lean_is_scalar` layer is
`dataRuntimeIncludes_dispatcher`, and `dispatcherIds`, with every declaration of the module
certified at `contractRuntime`. -/
theorem CalleeEntryReady.countedContractModuleCallRefines_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program (contractRuntime input.program entry entryHeap),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program
              (contractRuntime input.program entry entryHeap) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCounted excluded checked code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    CountedContractModuleCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  ready.countedContractModuleCallRefinesTied_linked links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced callees notExtern lines member
    value mapped

end Input

end Closing

end CertiLean.EndToEnd
