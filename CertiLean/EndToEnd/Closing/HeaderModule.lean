/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.EndToEnd.Closing.Shaped

/-!
# The module theorem at the inline-closure header

The counted route evaluates every C file with the inline-closure header. `Input.moduleCallRefines_header` is the module
theorem `moduleCallRefines_linked_at` for such an input, over the program and the runtime of the profile
`BodyProfile.header`. The claim has no premise on the memory of the caller: the validator takes the bodies without a
count, a shape or a contract.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **The members of a module of plain bodies refine under the closed calls of the module at the inline-closure header
(compiler IR → C refinement).** Every member is a `ReadyCallee` of the module over the program and the runtime of that
header (`callees`), the names in `links` have the functions of `lean.h` that their header rows and conversions describe
(`linked`), and no member is named by a modeled extern (`notExtern`). Then every terminating run of the body of a member
is a run of its Clight function, from every memory that holds the arguments. -/
theorem moduleCallRefines_header (input : Input) (inline : input.inlineClosure = true) {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees : ∀ member ∈ members,
      Nonempty (ReadyCallee input.programCertificate (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : Input} (mem : member ∈ members) (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefinesAt (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration) member.function
      member.declaration member.code := by
  have claim := moduleCallRefines_linked_at (input := input) (members := members) (member := member) links linked
    (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
  rw [input.program_eq_headerProgram inline] at claim
  exact claim callees notExtern mem value lookup

end CertiLean.EndToEnd.Closing.Input
