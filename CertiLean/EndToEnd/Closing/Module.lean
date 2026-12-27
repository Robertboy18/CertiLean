/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Line

/-!
# The module route of the validator

The callee and line routes certify one declaration as a module of one declaration: its calls of
itself run its body (`Primitives.closeCalls [declaration]`) and the function map has only its
Clight function (`Input.functions`). A body that calls other functions of its C file needs the
module of the functions it reaches. This file states the module theorem over the inputs of the
members of such a module (`Closing.Input`, one per C definition of one evaluation):

* `ModuleCallRefines program P function declaration code` (`Closing/Callee.lean`) is
  `CallRefines` in the model of the closed calls of the module `P` (`Primitives.closeCalls P`);
  `CallRefines` is its case `P = [declaration]` by definition;
* `moduleFunctions members` maps the name of each member to its Clight function, and maps no
  modeled extern when no member is one (`moduleFunctions_eq_none_of_mem_primNames`);
  `moduleLinkedFunctions members links` maps every other name to its function in the list `links`
  (`List.lookup`), such as the header-table functions of `lean.h`;
* `Input.CalleeEntryReady.readyCallee` and `Input.LineCalleeReady.readyCallee` give the
  `ReadyCallee` of a member from its readiness and the body validator's `CalleeBodyReady` of its
  body over the module;
* `moduleCallRefinesAt_of_members`: when every member is a `ReadyCallee` of the module or comes
  with the refinement of its Clight function (`MemberRefines`), every member refines under the
  closed calls of the module, in every runtime interface (compiler IR → C refinement): a caller from the
  certificates of its callees;
* `moduleCallRefines_linked_at`, its case where every member is a `ReadyCallee`: when each link is
  the function of the table body of its name, the table body of a narrow conversion `UInt8.toNat`,
  `UInt16.toNat` or `UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its
  alias `USize.toBitVec`, or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias
  `UInt64.toBitVec` (`Header.ExternLink`), every member is a `ReadyCallee` of the module at
  `moduleLinkedFunctions members links` in a runtime interface and no member is named by a modeled
  extern, every member's Clight function refines its body under the closed calls of the module in
  that runtime interface (`ModuleCallRefinesAt`, compiler IR → C refinement);
  `moduleCallRefinesAt_of_bodiesRefine` is the same from `BodiesRefine` (every module whose bodies
  refine, the case of callees with join points included), whose knot is
  `Source.closedCall_induction`; `moduleCallRefines_linked` is the case at `dispatcher program`
  (`ModuleCallRefines`), and `moduleCallRefines` its case of no link, at `moduleFunctions members`;
* `ReadyCallee.execution_closed`: the call of the lowered function of a `ReadyCallee` whose module
  is ready (every declaration a `ReadyCallee`, no primitive call answered by the function map) runs
  every run of its body under the closed calls of the module, in every runtime interface, from
  every related caller state and at every continuation (compiler IR → C refinement). It states the run itself
  (`ClightSemantics.Steps` from the call to a state in `ResultRelation`), where `ModuleCallRefines`
  states `CallRefines`, so a caller reads the final memory without fixing the runtime.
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

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Clight functions of the members of a module: the function of the first member whose
declaration is named `name`, and none when no member is; the names are compared by the UTF-8 bytes of their
components (`EmitC.Utf8.Name.bytesBEq`). -/
def moduleFunctions (members : List Input) (name : Name) : Option Clight.Function :=
  (members.find? fun member => member.declaration.name == name).map Input.function

end ByteComparisons

/-- `moduleFunctions` maps no name that no member's declaration has. -/
theorem moduleFunctions_eq_none {members : List Input} {name : Name}
    (absent : ∀ member ∈ members, member.declaration.name ≠ name) :
    moduleFunctions members name = none := by
  unfold moduleFunctions
  rw [EmitC.Utf8.Name.bytesBEq_eq, List.find?_eq_none.mpr fun member mem same => absent member mem (beq_iff_eq.mp same)]
  rfl

/-- When no member's declaration is named by a modeled extern, `moduleFunctions` maps no
modeled extern. -/
theorem moduleFunctions_eq_none_of_mem_primNames {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) {name : Name}
    (modeled : name ∈ Source.primNames) : moduleFunctions members name = none :=
  moduleFunctions_eq_none fun member mem same => notExtern member mem (same ▸ modeled)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The Clight functions of the members of a module (`moduleFunctions`), and at every name that no
member's declaration has the function of the list `links` (`List.lookup`): the module linked with
the functions of its callees that the lowered file defines, such as the table bodies of `lean.h`
functions. The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`). -/
def moduleLinkedFunctions (members : List Input) (links : List (Name × Clight.Function))
    (name : Name) : Option Clight.Function :=
  (moduleFunctions members name).or (links.lookup name)

end ByteComparisons

/-- `moduleLinkedFunctions` with the lookup of the links at the default comparison of names
(`Lean.Name.instBEq`), the function map of the links' refinements (`Header.callsRefine_externLinks`,
`Header.countedCallsRefine_externLinks`): the comparison by bytes is the default one
(`EmitC.Utf8.Name.bytesBEq_eq`). -/
theorem moduleLinkedFunctions_eq_or (members : List Input) (links : List (Name × Clight.Function)) :
    moduleLinkedFunctions members links =
      fun name => (moduleFunctions members name).or (links.lookup name) := by
  funext name
  unfold moduleLinkedFunctions
  rw [EmitC.Utf8.Name.bytesBEq_eq]

/-- With no link, `moduleLinkedFunctions` is `moduleFunctions`. -/
theorem moduleLinkedFunctions_nil (members : List Input) :
    moduleLinkedFunctions members [] = moduleFunctions members := by
  funext name
  simp only [moduleLinkedFunctions, List.lookup, Option.or_none]

namespace Input

variable {input : Input}

/--
The `ReadyCallee` of the declaration of an input whose `CalleeEntryReady` holds, with the facts
`body` of its body (`CalleeBody`) and the readiness `partialApplicationsReady` of its partial
applications in the Clight model of `program`, in a module `P` with the function map `functions`,
over every checked program `program` and runtime interface `runtime`: its generated callee is
`ready.calleeWith body program runtime partialApplicationsReady`, `functions` maps its name to its
Clight function (`lookup`), and its body is certified over that callee for the module
(`bodyReady`, which `BodyModule.validate_sound` gives).
-/
noncomputable def CalleeEntryReady.readyCallee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives
      functions input.declaration where
  callee := ready.calleeWith body program runtime partialApplicationsReady
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := lookup
  ready := bodyReady

/-- `CalleeEntryReady.readyCallee` for an input on the line route (`LineCalleeReady`), at the
facts `LineCalleeReady.calleeBody` of its body and the readiness
`LineReady.partialApplicationsReady` of its partial applications, over every checked program
`program`: its generated callee is `ready.callee program runtime`. -/
noncomputable def LineCalleeReady.readyCallee (ready : input.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.callee program runtime) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives
      functions input.declaration :=
  ready.toCalleeEntryReady.readyCallee ready.calleeBody ready.body.partialApplicationsReady lookup
    bodyReady

end Input

/--
**The members of a module linked with header-table functions refine under its closed calls when
the bodies of the module refine, in every runtime interface (compiler IR → C refinement).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input` (as for inputs of one evaluation), `links` a list of extern names with Clight functions
(`Header.ExternLink`), `runtime` a runtime interface and `projectionIds` projection identifiers,
and let no member be named by a modeled extern (`notExtern`). If the bodies of the module
`members.map Input.declaration` refine at the function map `moduleLinkedFunctions members links`,
the runtime `runtime` at `projectionIds` and the top-half primitives with the partial applications
at the arities of the module (`BodiesRefine`, which `bodiesRefine_of_moduleCallees` gives for the
body validator's callees and `bodiesRefine_of_joinedCallees` for callees whose bodies declare join
points), then for every member `member` whose declaration has the body `member.code` (`value`) and
whose name `moduleLinkedFunctions members links` maps to its Clight function (`lookup`) and whose
body refines from the arguments of its C definition (`run`, `BodyRefines`), that function refines
the body under the closed calls of the module in `runtime` at `projectionIds`
(`ModuleCallRefinesAt`).
The primitive calls refine over the linked map: no member's name is a
primitive (`notExtern`), and the calls of the linked names are header-row or conversion steps
(`Header.callsRefine_externLinks`); `callsRefine_closeCalls` closes the calls of the module.
-/
theorem moduleCallRefinesAt_of_bodiesRefine {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodies :
      BodiesRefine input.program runtime projectionIds (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (moduleLinkedFunctions members links))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function)
    (run :
      BodyRefines input.program runtime projectionIds (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (moduleLinkedFunctions members links) member.declaration) :
    ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or] at bodies lookup run
  have refined :=
    callsRefine_closeCalls
      (CallsRefine.or
        (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
          moduleFunctions_eq_none_of_mem_primNames notExtern
            (Source.Model.Prim.mem_primNames primitive))
        ((Header.callsRefine_externLinks input.programCertificate input.program rfl header runtime
          projectionIds linked undeclared).mono fun _ _ _ _ _ call => call))
      bodies
  intro arguments state entryState result bodyState typed bound execution
  exact run (Source.Model.prims.closeCalls (members.map Input.declaration)).call
    (fun _ _ _ _ _ call => call) refined member.code value member.function lookup arguments state
    entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
      (Source.Model.prims.closeCalls (members.map Input.declaration)).call _ _ _).symm.trans
      bound)
    execution

/-- What a member `member` of the module of the inputs `members` brings to
`moduleCallRefinesAt_of_members`, at the runtime interface `runtime`, the projection identifiers
`projectionIds` and the function map `functions`: a `ReadyCallee` of its declaration (its body
certified by the body validator), or the refinement of its Clight function (`ModuleCallRefinesAt`
under the closed calls of the module) with its body, its function in the map and one C parameter
per parameter that is not void, as a certificate of the member gives them. -/
def MemberRefines (input : Input) (members : List Input) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (functions : Name → Option Clight.Function) (member : Input) : Prop :=
  Nonempty
      (ReadyCallee input.programCertificate input.program runtime projectionIds
        (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        functions member.declaration) ∨
    (ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
        member.function member.declaration member.code ∧
      member.declaration.value = .code member.code ∧
      functions member.declaration.name = some member.function ∧
      (member.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        member.function.parameters.length)

/--
**The members of a module refine when each is certified or comes with its refinement, in every
runtime interface (compiler IR → C refinement).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input` (as for inputs of one evaluation), `links` a list of extern names with Clight functions
(`Header.ExternLink`: the table body of its name over an injective naming, the table body of a
narrow conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, the header's
`lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`, or the body of
`lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`), `runtime` a runtime
interface and `projectionIds` projection identifiers, no member named by a modeled extern
(`notExtern`), and let every member be a `ReadyCallee` of the module `members.map
Input.declaration` at the function map `moduleLinkedFunctions members links`, or come with the
refinement of its Clight function under the closed calls of the module (`MemberRefines`). Then for
every member `member` whose declaration has the body `member.code` (`value`) and whose name
`moduleLinkedFunctions members links` maps to its Clight function (`lookup`), that function refines
the body under the closed calls of the module in `runtime` at `projectionIds`
(`ModuleCallRefinesAt`).

The knot is `callsRefineWith_closeCalls` at the runs from the arguments that the C functions take:
the body of a `ReadyCallee` refines by its framed simulation (`EntriesCallee.bodyRefines`, with
the calls from all the arguments of `CallsRefineWith.ofEntries`), and the body of a member that
comes with its refinement by that refinement, since a run of its body under a call relation within
the closed calls of the module is a run under the closed calls (`Source.exec_mono`). A caller is
certified this way by composing the refinements of its callees.
-/
theorem moduleCallRefinesAt_of_members {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (callees : ∀ member ∈ members,
      MemberRefines input members runtime projectionIds (moduleLinkedFunctions members links)
        member)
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
  have lengths : ∀ d ∈ members.map Input.declaration, ∀ function,
      moduleLinkedFunctions members links d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length := by
    intro d declarationMem function mapped
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    rcases callees other otherMem with ready | ⟨-, -, otherLookup, length⟩
    · obtain ⟨callee⟩ := ready
      exact (callee.entriesCallee rfl).parameters_length mapped
    · rw [← Option.some.inj (otherLookup.symm.trans mapped)]
      exact length
  have entries :
      CallsRefineEntries input.program runtime projectionIds (members.map Input.declaration)
        (moduleLinkedFunctions members links)
        (Source.Model.prims.closeCalls (members.map Input.declaration)).call :=
    callsRefineWith_closeCalls
      (run := fun name => EntriesRun (ClightCallRun input.program runtime projectionIds)
        (members.map Input.declaration) name)
      (fun _ _ _ _ _ _ _ _ weaken entries => EntriesRun.imp entries fun _ ran => ran.mono weaken)
      (CallsRefineWith.entries (run := ClightCallRun input.program runtime projectionIds)
        (primsCall_outside undeclared) primitiveRuns)
      (fun _ closed refined d declarationMem body bodyValue function mapped arguments state
          entryState result bodyState typed bound execution => by
        refine .inl ⟨d, declarationMem, rfl, ?_⟩
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        rcases callees other otherMem with ready | ⟨given, otherValue, otherLookup, -⟩
        · obtain ⟨callee⟩ := ready
          exact (callee.entriesCallee rfl).bodyRefines closed
            (CallsRefineWith.ofEntries (run := ClightCallRun input.program runtime projectionIds)
              (fun _ _ _ _ _ _ _ length filtered ran =>
                ClightCallRun.allArguments length filtered ran)
              lengths refined)
            refined body bodyValue function mapped arguments state entryState result bodyState
            typed bound execution
        · cases Option.some.inj (otherLookup.symm.trans mapped)
          cases (DeclValue.code.inj (otherValue.symm.trans bodyValue) :)
          exact given arguments state entryState result bodyState typed
            ((Source.bindParams_withCall
              (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration))))
              (Source.Model.prims.closeCalls (members.map Input.declaration)).call _ _ _).trans
              bound)
            (Source.exec_mono closed execution))
  have refined :=
    CallsRefineWith.ofEntries (run := ClightCallRun input.program runtime projectionIds)
      (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRun.allArguments length filtered ran)
      lengths entries
  intro arguments state entryState result bodyState typed bound execution
  rcases callees member mem with ready | ⟨given, -, -, -⟩
  · obtain ⟨callee⟩ := ready
    exact (callee.entriesCallee rfl).bodyRefines (fun _ _ _ _ _ call => call) refined entries
      member.code value member.function lookup arguments state entryState result bodyState typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
        (Source.Model.prims.closeCalls (members.map Input.declaration)).call _ _ _).symm.trans
        bound)
      execution
  · exact given arguments state entryState result bodyState typed bound execution

/--
**The members of a module linked with header-table functions refine under its closed calls, in
every runtime interface (compiler IR → C refinement).** `moduleCallRefinesAt_of_members` when every member is a
`ReadyCallee` of the module at the function map `moduleLinkedFunctions members links`, the runtime
`runtime` at `projectionIds` and the top-half primitives with the partial applications at the
arities of the module (`callees`).
-/
theorem moduleCallRefines_linked_at {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program runtime projectionIds
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code :=
  moduleCallRefinesAt_of_members links linked runtime projectionIds
    (fun other otherMem => .inl (callees other otherMem)) notExtern mem value lookup

/--
**The members of a module linked with header-table functions refine under its closed calls
(compiler IR → C refinement).**

`moduleCallRefines_linked_at` at the runtime of the closed theorems `dispatcher input.program`
with its projection identifiers `dispatcherIds`: let `members` be inputs of C definitions whose
programs and program certificates are those of `input` (as for inputs of one evaluation), `links`
a list of extern names with Clight functions, each the function of the table body of its name over
an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or
`UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), every member's declaration a `ReadyCallee` of the module
`members.map Input.declaration` at the function map `moduleLinkedFunctions members links`, the
runtime `dispatcher input.program` and the top-half primitives with the partial applications at the
arities of the module (`callees`), and no member named by a modeled extern (`notExtern`). Then for
every member `member` whose declaration has the body `member.code` (`value`) and whose name
`moduleLinkedFunctions members links` maps to its Clight function (`lookup`), that function refines
the body under the closed calls of the module (`ModuleCallRefines`).
-/
theorem moduleCallRefines_linked {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (dispatcher input.program)
            dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code :=
  moduleCallRefines_linked_at links linked _ _ callees notExtern mem value lookup

/--
**The members of a module refine under its closed calls (compiler IR → C refinement).**

`moduleCallRefines_linked` with no link: let `members` be inputs of C definitions whose programs
and program certificates are those of `input` (as for inputs of one evaluation), every member's
declaration a `ReadyCallee` of the module `members.map Input.declaration` at the function map
`moduleFunctions members`, the runtime `dispatcher input.program` and the top-half primitives with
the partial applications at the arities of the module (`callees`), and no member named by an
modeled extern (`notExtern`). Then for every member `member` whose declaration has the body
`member.code` (`value`) and whose name `moduleFunctions members` maps to its Clight function
(`lookup`), that function refines the body under the closed calls of the module
(`ModuleCallRefines`).
-/
theorem moduleCallRefines {input : Input} {members : List Input}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (dispatcher input.program)
            dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    ModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code := by
  rw [← moduleLinkedFunctions_nil] at callees lookup
  exact moduleCallRefines_linked [] (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    callees notExtern mem value lookup

end Closing

/--
**The call of a generated function of a module runs its body, at every runtime and continuation
(compiler IR → C refinement).**

Let the checked program `program` be assembled from `certified` (`checkedProgramInput`), every
declaration of the module `P` be a `ReadyCallee` of `functions` over the primitives `primitives`
with the partial applications at the arities of `P` (`callees`), no primitive call of `primitives`
answer a name that `functions` maps (`primitiveCalls`), and `root` be a `ReadyCallee` of a
declaration `declaration`, of `P` or not, whose body is `code` (`value`) and whose name
`functions` maps to `function` (`lookup`). For every runtime interface `runtime` and continuation
`continuation`, from a memory `memory` related to the source state `state` at `allocation`
(`AllocationStateRelation`) whose `reserved` blocks are valid in it, argument values related to
the arguments of the parameters that are not void (`nonvoidEntries`) and cast to the parameter
types of `function`, arguments of the parameter types of
`declaration` bound in the frame `Source.Model.enter state` to `entryState`, and every execution
of `code` from `entryState` to `sourceResult` in the model of the closed calls of `P`
(`Primitives.closeCalls P`), the internal call of `function` on the argument values takes Clight1
steps to a state related to `sourceResult` by `ResultRelation`, rooted at the entry locals and
world of the call.

The body is entered by `GeneratedCallee.locatedRootAt` under `continuation`, simulated by the
framed simulation of the certified body (`CalleeBodyReady.framedLocatedRecursive`) whose calls
refine by `lower_refines` and `lower_refines_entries`, and run from the internal call by
`BodyCertificate.internalExecution`.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.execution_closed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (root :
      ReadyCallee certified program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions declaration)
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (primitiveCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → functions name = none)
    {code : Code .impure} (value : declaration.value = .code code)
    {function : Clight.Function} (lookup : functions declaration.name = some function)
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {arguments : List CertiLean.Runtime.Value} {argumentValues : List Value}
    {state entryState : CertiLean.Runtime.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (nonvoidEntries declaration.params.toList arguments)
        argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues)
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    {sourceResult : ExecResult (CertiLean.Runtime.model (primitives.closeCalls P))}
    (execution :
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
        sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues continuation memory) traces
          targetState ∧
        ResultRelation program runtime (primitives.closeCalls P) projectionIds
          continuation.callContinuation entryLocals rootAllocation sourceResult targetState := by
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := root
  obtain rfl : callee.lowered.function = function :=
    Option.some.inj (functionLookup.symm.trans lookup)
  obtain rfl : callee.code = code := DeclValue.code.inj (callee.value.symm.trans value)
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨located⟩⟩ :=
    callee.locatedRootAt continuation bound relation related casted
  obtain ⟨certificate⟩ :=
    located.body_of_located callee.joinPoints fun entryLocated =>
      (ready.framedLocatedRecursive (R := (primitives.closeCalls P).call) checkedProgramInput
        baseContext_eq (fun _ _ _ _ _ call => call)
        (lower_refines checkedProgramInput callees primitiveCalls).1
        (fun _ _ => lower_refines_entries checkedProgramInput callees primitiveCalls)
        callee.returnTypesReady)
      reservedValid
      (relation.avoidsReserved_of_extends reservedValid entryExtension)
      (by
        rw [relation.targetNext_eq]
        exact BlockEmbedding.Extends.targetBound entryExtension)
      (fun found isReserved =>
        Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, found⟩)))
      entryLocated
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter _ state) bound)
      (BlockAllocation.Extends.refl _)
      (preservation.preservesReservedBlocks reservedValid)
      execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  obtain ⟨resultRelated, -⟩ := certificate.resultRelated
  exact ⟨entryLocals, entryAllocation, traces, _, steps, resultRelated⟩

end CertiLean.EndToEnd
