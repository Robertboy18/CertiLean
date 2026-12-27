/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Calls
public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.Simulation.Concrete.Call.EntriesKnot
public import CertiLean.Simulation.Concrete.Jump.Module

/-!
# Modules whose members may declare join points

`Closing.moduleCallRefinesAt_of_joinedMembers` is the module theorem of `Closing.Module` for
members whose bodies may declare join points: if the declaration of every input of `members`,
linked with header-table functions, is an `EntriesCallee` or a `JoinedModuleCallee` of the linked
function map `moduleLinkedFunctions members links` (`Nonempty`, so that the premise is a
proposition over the members), the Clight function of every member refines its body with the
calls of the module closed (`ModuleCallRefinesAt`). The calls of the module are closed from the
arguments that the C functions take (`callsRefineEntriesWith_closeCalls`), so a body may call a
member with a void parameter. `Closing.moduleCallRefinesAt_of_joinedCallees` is the case where
every member is a `JoinedModuleCallee`. Compiler IR → C refinement, for every module and every member.

`Closing.Input.CalleeEntryReady.joinCallsModuleCallee_check` gives a `JoinedModuleCallee` for a
member of the join route with call `let`s, from the kernel's reductions of its body check and of
the header certificates of the profile; `ReadyCallee.entriesCallee` gives an `EntriesCallee` for
a member of the line route.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/--
**The members of a module whose callees may declare join points refine under the closed calls
of the module (compiler IR → C refinement).** For a list `links` of extern names with Clight functions
(`Header.ExternLink`) and a module of the inputs `members` whose names are no modeled extern
(`notExtern`): if the declaration of every member is an `EntriesCallee` (a member of the line
route, `ReadyCallee.entriesCallee`) or a `JoinedModuleCallee` for the top-half primitives with
the partial applications at the arities of the module and the linked function map
`moduleLinkedFunctions members links`, then the Clight function of every member that the map
finds refines its body with the calls of the module closed (`ModuleCallRefinesAt`). The bodies of
the module refine from the arguments that the C functions take (`BodiesRefineEntriesWith`): under
calls that refine so, the calls also refine from all the arguments (`CallsRefineWith.ofEntries`),
which is what a `JoinedModuleCallee` takes (`JoinedModuleCallee.bodyRefines`), while an
`EntriesCallee` takes both (`EntriesCallee.bodyRefines`); `callsRefineEntriesWith_closeCalls`
closes the calls of the module, from primitive calls whose names no member has
(`CallsRefineWith.entries`). For every module.
-/
theorem moduleCallRefinesAt_of_joinedMembers {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (callees :
      ∀ member ∈ members,
        Nonempty
            (EntriesCallee input.program runtime projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration) ∨
          Nonempty
            (JoinedModuleCallee input.program runtime projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  have length :
      ∀ d ∈ members.map Input.declaration, ∀ function,
        moduleLinkedFunctions members links d.name = some function →
          (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
            function.parameters.length := by
    intro d declarationMem function mapped
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    rcases callees other otherMem with callee | callee
    · exact callee.elim fun callee => callee.parameters_length mapped
    · exact callee.elim fun callee => callee.parameters_length mapped
  have bodies :
      BodiesRefineEntriesWith (ClightCallRun input.program runtime projectionIds)
        (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (moduleLinkedFunctions members links) := by
    intro R closed entries d declarationMem
    have refined :=
      CallsRefineWith.ofEntries (run := ClightCallRun input.program runtime projectionIds)
        (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRun.allArguments length filtered ran)
        length entries
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    rcases callees other otherMem with callee | callee
    · exact callee.elim fun callee => callee.bodyRefines closed refined entries
    · exact callee.elim fun callee => callee.bodyRefines R closed refined
  obtain ⟨header⟩ := input.headerCertificates.2
  have primitiveRuns :
      CallsRefine input.program runtime projectionIds (members.map Input.declaration)
        (moduleLinkedFunctions members links) Source.Model.prims.call := by
    rw [moduleLinkedFunctions_eq_or]
    exact CallsRefine.or
      (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
        moduleFunctions_eq_none_of_mem_primNames notExtern
          (Source.Model.Prim.mem_primNames primitive))
      ((Header.callsRefine_externLinks input.programCertificate input.program rfl header runtime
        projectionIds linked undeclared).mono fun _ _ _ _ _ call => call)
  intro arguments state entryState result bodyState typed bound execution
  exact bodies _ (fun _ _ _ _ _ call => call)
    (callsRefineEntriesWith_closeCalls (fun _ _ _ _ _ _ _ weaken ran => ran.mono weaken)
      (CallsRefineWith.entries (run := ClightCallRun input.program runtime projectionIds)
        (primsCall_outside undeclared) primitiveRuns)
      bodies)
    member.declaration (List.mem_map_of_mem mem) member.code value member.function lookup
    arguments state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
      (Source.Model.prims.closeCalls (members.map Input.declaration)).call _ _ _).symm.trans
      bound)
    execution

/--
**The members of a module whose callees are `JoinedModuleCallee`s refine under the closed calls
of the module (compiler IR → C refinement):** `moduleCallRefinesAt_of_joinedMembers` when the declaration of
every member is a `JoinedModuleCallee` of the linked function map `moduleLinkedFunctions members
links`. For every module.
-/
theorem moduleCallRefinesAt_of_joinedCallees {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (JoinedModuleCallee input.program runtime projectionIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code :=
  moduleCallRefinesAt_of_joinedMembers links linked runtime projectionIds
    (fun other otherMem => .inr (callees other otherMem)) notExtern mem value lookup

namespace Input

/-- The `JoinedModuleCallee` of `CalleeEntryReady.joinCallsModuleCallee` at a profile at the header
of the input, from the kernel's reduction of the body check `joinStepsBodyWith` with the call
`let`s of `JoinCallStep.check` over the module `P` (`checked`) and of the profile's header
certificates of the specialized boxing helpers (`boxes`) and of `lean_ctor_set` (`setter`): the
form certify uses. For every module, function map, profile and call table. -/
theorem CalleeEntryReady.joinCallsModuleCallee_check {input : Input}
    (ready : input.CalleeEntryReady)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (module : BodyModule input.program functions)
    (checked :
      input.joinStepsBodyWith (JoinCallStep.check profile module P input.directContext
        input.function) (lineArity input.directContext) = true)
    (lookup : functions input.declaration.name = some input.function)
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true) :
    Nonempty
      (JoinedModuleCallee input.program (dispatcher input.program) dispatcherIds P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions
        input.declaration) :=
  ⟨ready.joinCallsModuleCallee profile module (JoinStepsBody.of_check checked) lookup
    (fun type => Classical.choice ((profile.scalarBoxHeader.get boxes).down type))
    (Classical.choice (profile.setterHeader.get setter).down)⟩

end Input

end Closing

end CertiLean.EndToEnd
