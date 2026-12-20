/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Counted
import CertiLean.Tactic.Axioms

/-!
# A caller from the refinements of its callees

`Closing.moduleCallRefinesAt_of_members` certifies the members of a module when each is a
`ReadyCallee` or comes with the refinement of its Clight function (`Closing.MemberRefines`), and
`Closing.moduleCountedRefinesWith_of_members` does the same with the counts, when each has a
`CalleeBodyReadyAt … counted` body or comes with its refinement from headroom 0 to headroom 0
(`Closing.MemberCountedRefines`). The tests restate both at the dispatcher with callees given by
their refinements, check that the refinement each proves of a member is the one a given member of
the same module brings, and check the axioms.
-/

namespace CertiLeanTest.Certify.CalleeKnot

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The general statement at the dispatcher: a caller whose callees are each certified by the body
validator or given with their refinement (`ModuleCallRefines`, the second case of
`Closing.MemberRefines`) refines. -/
theorem callerRefines {input : Closing.Input} {members : List Closing.Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : ∀ member ∈ members,
      Nonempty (ReadyCallee input.programCertificate input.program (dispatcher input.program)
        dispatcherIds (members.map Closing.Input.declaration)
        (Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls (members.map Closing.Input.declaration)))
        (Closing.moduleLinkedFunctions members links) member.declaration) ∨
      (ModuleCallRefines input.program (members.map Closing.Input.declaration) member.function
          member.declaration member.code ∧
        member.declaration.value = .code member.code ∧
        Closing.moduleLinkedFunctions members links member.declaration.name =
          some member.function ∧
        (member.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          member.function.parameters.length))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Closing.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : Closing.moduleLinkedFunctions members links member.declaration.name =
      some member.function) :
    ModuleCallRefines input.program (members.map Closing.Input.declaration) member.function
      member.declaration member.code :=
  Closing.moduleCallRefinesAt_of_members links linked _ _ callees notExtern mem value lookup

/-- A member that the knot certifies is a given member of the same module: its refinement, body,
lookup and C parameter count are the second case of `Closing.MemberRefines`. -/
example {input : Closing.Input} {members : List Closing.Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (callees : ∀ member ∈ members,
      Closing.MemberRefines input members runtime projectionIds
        (Closing.moduleLinkedFunctions members links) member)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Closing.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : Closing.moduleLinkedFunctions members links member.declaration.name =
      some member.function)
    (length : (member.declaration.params.toList.filter fun parameter =>
        !parameter.type.isVoid).length = member.function.parameters.length) :
    Closing.MemberRefines input members runtime projectionIds
      (Closing.moduleLinkedFunctions members links) member :=
  .inr ⟨Closing.moduleCallRefinesAt_of_members links linked runtime projectionIds callees
    notExtern mem value lookup, value, lookup, length⟩

/-- The counted statement at the dispatcher: a caller whose callees each have a counted body or
are given with their refinement from headroom 0 to headroom 0 (the second case of
`Closing.MemberCountedRefines`) refines from headroom 0 to headroom 0 under the closed calls of the
module. -/
theorem countedCallerRefines {input : Closing.Input} {members : List Closing.Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    (callees : ∀ member ∈ members,
      Closing.MemberCountedRefines input members input.program (dispatcher input.program)
        dispatcherIds (GlobalInfo.ofDecls (members.map Closing.Input.declaration))
        (Closing.moduleLinkedFunctions members links) counted member)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Closing.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : Closing.moduleLinkedFunctions members links member.declaration.name =
      some member.function) :
    CountedBodyRefines input.program (dispatcher input.program) dispatcherIds
      (Source.Model.prims.closeCalls (members.map Closing.Input.declaration)) member.function
      member.declaration member.code 0 :=
  Closing.moduleCountedRefinesWith_of_members rfl links linked callees notExtern nodup mem value
    lookup

/-- A member that the counted knot certifies is a given member of the same module: its refinement,
body, lookup and C parameter count are the second case of `Closing.MemberCountedRefines`. -/
example {input : Closing.Input} {members : List Closing.Input} {program : CheckedProgram}
    {runtime : Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    (callees : ∀ member ∈ members,
      Closing.MemberCountedRefines input members program runtime projectionIds globals
        (Closing.moduleLinkedFunctions members links) counted member)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Closing.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : Closing.moduleLinkedFunctions members links member.declaration.name =
      some member.function)
    (length : (member.declaration.params.toList.filter fun parameter =>
        !parameter.type.isVoid).length = member.function.parameters.length) :
    Closing.MemberCountedRefines input members program runtime projectionIds globals
      (Closing.moduleLinkedFunctions members links) counted member :=
  .inr ⟨Closing.moduleCountedRefinesWith_of_members checkedProgramInput links linked callees
    notExtern nodup mem value lookup, value, lookup, length⟩

/--
info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms Closing.moduleCallRefinesAt_of_members Closing.moduleCallRefines_linked_at
  callerRefines Closing.moduleCountedRefinesWith_of_members
  Closing.moduleEntryCountedRefinesWith_linked countedCallerRefines

end CertiLeanTest.Certify.CalleeKnot
