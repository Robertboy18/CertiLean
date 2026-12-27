/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Deep.Sets
public import CertiLean.Contract.DropsModule

/-!
# The members of a module with checked drops that project the fields of their parameters

`ContractModuleCallRefinesOn pre` is `CountedDropsContractModuleCallRefinesOver` from the calls of
any precondition `pre` of the arguments and the caller state; `moduleCallRefinesOn` proves it for
a module whose primitive calls refine from the calls of `pre` (`CallsRefineOn`) and whose bodies
refine from them (`BodiesRefineOnEntries`), with the knot `callsRefineEntriesOn_closeCalls`.

`DeepSetsContractModuleCallRefinesOver` is `ContractModuleCallRefinesOn` at
`deepSetsArguments P sets.deep` for lists `sets : DeepSets` of locals with a depth each per
declaration name: the arguments are, at the parameters named at a depth in the list of the callee,
big numbers at depth 0 and constructor objects whose heap fields have the depth one less at the
other depths (`State.DeepParams`). For a
module whose bodies pass `ContractLine.checkCountedWith drops`, whose bodies of the names `names`
pass `bigResultBody` and that passes `deepSetsModule P sets names`, its bodies refine from the
calls of `deepSetsArguments P sets.deep`
(`MpzGhost.Framed.deepSetsModuleBodiesRefineOn`), and so do its members at every framed ghost
whose primitive calls refine from them (`Closing.Input.deepSetsModuleCallRefinesOver`).
`DeepSetsModuleCallRefines` and `HeaderDeepSetsModuleCallRefines` are the claim at the
runtimes of `CountedDropsModuleCallRefines` and `HeaderCountedDropsModuleCallRefines`.
`Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked` proves the claim for such
a module at the ghost `MpzGhost.withWord` and the callees of `Closing.Input.ModuleCallees`, the
premises of `CalleeEntryReady.countedDropsModuleCallRefinesOver_linked` with `deepSetsModule`
at `sets` in place of `countedBigLetsModule`. It holds for every program and every `sets`.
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

/-- `CountedDropsContractModuleCallRefinesOver` from the calls of the precondition `pre`: every
terminating run of the body `code` of `declaration` over the closed calls of `P`, from a state at
which `pre declaration.name` holds of the arguments, is a run of `function` from the entries of the
arguments at the parameters that are not void (`nonvoidEntries`, the arguments of the C function)
under the counts and the tie, both at the headed ghost `(ghostOf entry entryHeap).headed`
(`MpzGhost.headed`) of the ghost `ghostOf entry entryHeap` of the entry world and entry heap. -/
def ContractModuleCallRefinesOn
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    pre declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed) projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/-- `ContractModuleCallRefinesOn` from the calls of `deepSetsArguments P sets.deep`:
the arguments are `State.DeepParams` at the locals and depths of `sets.deep`, at the declaration
of `P` with the name of the call. -/
def DeepSetsContractModuleCallRefinesOver (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (sets : DeepSets) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractModuleCallRefinesOn (deepSetsArguments P sets.deep) base ghostOf program
    projectionIds P function declaration code

/-- `DeepSetsContractModuleCallRefinesOver` at the runtime of the closed theorems
`dispatcher program`, the projection identifiers `dispatcherIds` and the ghost
`MpzGhost.withWord entry entryHeap` of the entry world and entry heap. -/
def DeepSetsModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (sets : DeepSets) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  DeepSetsContractModuleCallRefinesOver (fun _ => dispatcher program) MpzGhost.withWord
    program dispatcherIds P sets function declaration code

/-- `DeepSetsContractModuleCallRefinesOver` at the data runtime layers over `dispatcherBase` at
the generated-main projection identifiers and the ghost `MpzGhost.withWord entry entryHeap` of the
entry: the claim of a module with checked drops and projected parameter fields at the
inline-closure header. -/
def HeaderDeepSetsModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (sets : DeepSets) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  DeepSetsContractModuleCallRefinesOver
    (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection)
    MpzGhost.withWord program Program.GeneratedMainInlineHeader.identifiers.projection P sets
    function declaration code

namespace Closing

namespace Input

variable {input : Input}

/--
**The members of a module refine from the calls of a precondition.**

For a runtime `base ghost`, a ghost `ghostOf entry entryHeap`, a program `program`, projection
identifiers `projectionIds`, a module `P` and a function map `functions`: if at the headed ghost
`(ghostOf entry entryHeap).headed` of every entry world and entry heap the primitive calls refine
from the calls of `pre` (`primitives`; `CallsRefineAt.on` from all arguments), the bodies of `P`
over the source primitives with the partial applications of `P` refine from them, also from the
arguments of their parameters that are not void (`refined`, `BodiesRefineOnEntries`), no
declaration of `P` has the name of a modeled extern (`notExtern`) and the function of every
declaration of `P` has one C parameter per non-void parameter (`length`), then the function that
`functions` gives the name of a declaration of `P` refines its body from the calls of `pre`, from
the arguments of its parameters that are not void (`ContractModuleCallRefinesOn`). The knot is
`callsRefineEntriesOn_closeCalls`, from the primitive calls, which are of names that no
declaration of `P` has (`primsCall_outside`). It holds for every program, every ghost and every
precondition.
-/
theorem moduleCallRefinesOn
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn pre (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    (refined :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        BodiesRefineOnEntries pre (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
          program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ContractModuleCallRefinesOn pre base ghostOf program projectionIds P function declaration
      code := by
  intro entry entryHeap arguments state entryState result bodyState typed holds bound execution
  have entries := callsRefineEntriesOn_closeCalls
    ((primitives entry entryHeap).entries (primsCall_outside notExtern)) length
    (refined entry entryHeap)
  exact refined entry entryHeap (Source.Model.prims.closeCalls P).call (fun _ _ _ _ _ call => call)
    (CallsRefineOn.ofEntries length entries) entries
    declaration member code value function mapped arguments state entryState result bodyState
    typed holds
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (Source.Model.prims.closeCalls P).call _ _ _).symm.trans bound)
    execution

/-- **The members of a module that passes `deepSetsModule` refine from the calls of
`deepSetsArguments` at every framed ghost.** For a runtime `base ghost`, a framed ghost
`ghostOf entry entryHeap` of every entry world and entry heap (`framed`), projection identifiers
`projectionIds`, a module `P`, lists `sets` and a function map `functions`: if at the headed ghost
of every entry world and entry heap the primitive calls refine from the calls of
`deepSetsArguments P sets.deep` (`primitives`), every declaration of `P` has a
generated callee whose body is certified at `counted = true` and `drops` (`callees`), every body
passes `ContractLine.checkCountedWith drops excluded checked` (`lines`), the bodies of the names
`names` pass `bigResultBody` (`bodies`), the module passes `deepSetsModule` at `sets` and `names`
(`fields`) and no declaration of `P` has the name of a modeled extern (`notExtern`), then the
function that `functions` gives the name of a declaration of `P` refines its body from the calls of
`deepSetsArguments P sets.deep` (`DeepSetsContractModuleCallRefinesOver`). It is
`moduleCallRefinesOn` at the bodies of `MpzGhost.Framed.deepSetsModuleBodiesRefineOn`, where the
C parameters of a member's function are its non-void parameters (`JoinedCallee.parameters_length`
at the callees). It holds for every program, every framed ghost and every `sets`. -/
theorem deepSetsModuleCallRefinesOver {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {sets : DeepSets} {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (deepSetsArguments P sets.deep)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (fields : deepSetsModule P sets names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    DeepSetsContractModuleCallRefinesOver base ghostOf input.program projectionIds P sets function
      declaration code :=
  moduleCallRefinesOn primitives
    (fun entry entryHeap =>
      (framed entry entryHeap).deepSetsModuleBodiesRefineOn rfl (callees entry entryHeap) lines
        bodies fields)
    notExtern
    (fun d found _ mapped => by
      obtain ⟨callee, rfl, _, functionLookup, _⟩ :=
        callees (BlockAllocation.entry .one) CertiLean.Runtime.Heap.empty d found
      cases Option.some.inj (functionLookup.symm.trans mapped)
      exact callee.parameters_length)
    member value mapped

/-- The generated callees of the members `members` of a module at the headed ghost of every entry
world and entry heap (`MpzGhost.withWord`, `MpzGhost.headed`) over the base runtime `runtime`:
for every declaration of the module, a callee of the program of the input with that declaration,
the base context of the input, the function of `contractModuleFunctions` at its name and a body
ready with the drops flag `drops` (`CalleeBodyReadyWith`). It is the premise `callees` of
`CalleeEntryReady.countedDropsModuleCallRefinesOver_linked`. -/
def ModuleCallees (input : Input) (members : List Input) (links : List (Name × Clight.Function))
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (selection : ContractSelection) (intIds : NatToIntClight.Identifiers) (drops : Bool) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ∀ d ∈ members.map Input.declaration,
      ∃ callee : GeneratedCallee input.program
          (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
        callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
        input.contractModuleFunctions members links selection false intIds d.name =
          some callee.lowered.function ∧
        CalleeBodyReadyWith input.programCertificate input.program
          (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
          projectionIds (members.map Input.declaration)
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (input.contractModuleFunctions members links selection false intIds) callee true [] []
          false drops callee.code

/-- **The members of a module of contract members that passes `deepSetsModule` refine from the
calls of `deepSetsArguments` at the ghost `MpzGhost.withWord`.** For an input whose
`CalleeEntryReady` holds, the links and selection of
`CalleeEntryReady.countedContractModuleCallRefines_linked`, a base runtime `runtime` whose
`lean_is_scalar` layer is `isScalar`, the callees `callees` (`ModuleCallees`), members none of
whose declarations is named by a modeled extern (`notExtern`), bodies passing
`ContractLine.checkCountedWith drops excluded checked` (`lines`), the bodies of the names `names`
passing `bigResultBody` (`bodies`) and the module passing `deepSetsModule` at lists `sets` and
`names` (`fields`, decided by the kernel), the function of a member refines its body from the
calls of `deepSetsArguments` at `sets` (`DeepSetsContractModuleCallRefinesOver`): it is
`deepSetsModuleCallRefinesOver` at the frame law `MpzGhost.withWord_framed`, whose primitive
calls are `CalleeEntryReady.countedModulePrimitivesRefineAt` at the headed ghost
(`MpzGhost.Framed.headed`) on every precondition (`CallsRefineAt.on`). It holds for every program
and every `sets`. -/
theorem CalleeEntryReady.deepSetsModuleCallRefinesOver_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees : input.ModuleCallees members links runtime projectionIds selection intIds drops)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    {sets : DeepSets}
    (fields : deepSetsModule (members.map Input.declaration) sets names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    DeepSetsContractModuleCallRefinesOver (fun _ => runtime) MpzGhost.withWord input.program
      projectionIds (members.map Input.declaration) sets function declaration code :=
  deepSetsModuleCallRefinesOver (base := fun _ => runtime) MpzGhost.withWord_framed
    (fun entry entryHeap => (ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap).headed).on)
    callees lines bodies fields
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    member value mapped

end Input

end Closing

end CertiLean.EndToEnd
