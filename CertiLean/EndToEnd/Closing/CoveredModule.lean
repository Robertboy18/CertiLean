/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Shaped
import CertiLean.EndToEnd.EntryCheck.Callees
import CertiLean.Simulation.Concrete.Heap.CoveredImage
import CertiLean.Tactic.Body.CoveredProfile

/-!
# Covered signatures and the covered claim of a module of inputs

* `CoveredEntryRefines`: the claim of the covered route for a name of a module at a counted
  signature (claim level 1): called on arguments placed by a heap image whose owned arguments
  share no object, the generated function returns a value related to the result of every closed
  call of the name (the conclusion of `CoveredModule.returning_of_imageArguments`);
  `CoveredModule.coveredEntryRefines` gives it at every signature of a covered module.

For an input evaluated with the inline-closure header and a module of inputs `members`, whose
Clight functions `Closing.moduleFunctions members` maps by declaration name:

* `Closing.Input.exists_coveredModule`: when every member has a generated callee over
  `input.headerProgram inline` and `input.headerRuntime inline` with its declaration, the base
  context of the input and the member's function, whose body passes `checkCoveredBody` on its owned
  parameters within a budget at most its cost, and no member is named by a modeled extern, the
  declarations of the members form a `CoveredModule` at signatures that map every member to a
  callee of it with the member's function at its cost (`CoveredModule.exists_of_header` over the
  members' declarations).
* `Closing.Input.coveredEntryRefines`: at the same premises, every member has a signature with its
  declaration, function and cost at which `CoveredEntryRefines` holds.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}

/-- **The claim of the covered route (claim level 1).** For the name `name` of the module `P` over
`primitives` at the counted signature `signature`: for arguments placed by a heap image
(`ImageArguments`) of the parameter types, whose owned arguments share no object with each other
or with the object fields of the image (`ImageUnshared`), cast to the parameter types of the
generated function in the memory built from `initialMemory`, and every headroom with
`1 + (headroom + signature.cost) < 2 ^ 31`, some world carries the `HeapBoundary` of the source
state of the image in the placed memory, and every closed call of `P` of the name on the source
arguments from that state is matched, at every call continuation, by the call of the generated
function: it steps to a state that returns a value related to the source result in a world
extending the first. -/
def CoveredEntryRefines (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure)) (name : Name)
    (signature : CountedSignature certified program runtime) : Prop :=
  ∀ (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat},
    1 + (headroom + signature.cost) < 2 ^ 31 →
    ParametersTyped signature.callee.declaration.params.toList inputs.sources →
    ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values) →
    ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name inputs.sources inputs.image.source
              finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal signature.callee.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue

/-- Every signature of a covered module has the claim of the covered route
(`CoveredModule.returning_of_imageArguments`). -/
theorem CoveredModule.coveredEntryRefines {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures) {name : Name}
    {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    CoveredEntryRefines projectionIds primitives P name signature :=
  fun inputs initialMemory {_} room typed unshared casted =>
    module.returning_of_imageArguments signature_eq inputs initialMemory room typed unshared casted

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing

/-- `moduleFunctions members` maps only names of the members' declarations. -/
theorem moduleFunctions_mapped {members : List Input} {name : Name} {function : Clight.Function}
    (lookup : moduleFunctions members name = some function) :
    ∃ d ∈ members.map Input.declaration, d.name = name := by
  unfold moduleFunctions at lookup
  rw [EmitC.Utf8.Name.bytesBEq_eq] at lookup
  obtain ⟨member, found, -⟩ := Option.map_eq_some_iff.mp lookup
  have holds := List.find?_some found
  exact ⟨member.declaration, List.mem_map_of_mem (List.mem_of_find?_eq_some found),
    beq_iff_eq.mp holds⟩

namespace Input

/--
**A module of inputs whose generated bodies pass the covered check has covered signatures, for
all programs.** For an input evaluated with the inline-closure header (`inline`), a profile
`callProfile` at the arities of the members' declarations, a call table `module` over
`moduleFunctions members` and costs `costs`: let every member have a generated callee with its
declaration, the base context of the input and the member's function, whose body passes
`checkCoveredBody` on its owned parameters with the call check of the call table within a budget at
most the member's cost (`callees`); let no member be named by a modeled extern (`notExtern`), the
declaration names be distinct (`nodup`) and every member's parameters distinct (`distinct`). Then
signatures exist that make the members' declarations a `CoveredModule` and map every member's name
to a callee of its declaration with the member's function at its cost
(`CoveredModule.exists_of_header`, `moduleFunctions_of_mem`).
-/
theorem exists_coveredModule (input : Input) (inline : input.inlineClosure = true)
    {members : List Input}
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ signatures : Name → Option (CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerRuntime inline)),
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) signatures ∧
        ∀ member ∈ members, ∃ signature, signatures member.declaration.name = some signature ∧
          signature.callee.declaration = member.declaration ∧
          signature.cost = costs member.declaration.name ∧
          signature.callee.lowered.function = member.function := by
  obtain ⟨signatures, covered, named, -⟩ := CoveredModule.exists_of_header input.programCertificate []
    (input.inlineHeader_build_eq inline) (GlobalInfo.ofDecls (members.map Input.declaration))
    callProfile module costs
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees member inMembers)
    (by rw [List.map_map]; exact nodup)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern member inMembers (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct member inMembers)
  refine ⟨signatures, covered, fun member mem => ?_⟩
  obtain ⟨signature, signature_eq, declaration_eq, cost_eq, lookup⟩ :=
    named _ (List.mem_map_of_mem mem)
  exact ⟨signature, signature_eq, declaration_eq, cost_eq,
    Option.some.inj (lookup.symm.trans (moduleFunctions_of_mem nodup mem))⟩

/--
**Every member of a module of inputs whose generated bodies pass the covered check has the claim
of the covered route, for all programs.** At the premises of `exists_coveredModule`, every member
has a counted signature with its declaration, its Clight function and its cost at which
`CoveredEntryRefines` holds for its name in the module of the members' declarations
(`CoveredModule.coveredEntryRefines`).
-/
theorem coveredEntryRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input}
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∀ member ∈ members, ∃ signature : CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerRuntime inline),
      signature.callee.declaration = member.declaration ∧
        signature.callee.lowered.function = member.function ∧
        signature.cost = costs member.declaration.name ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) member.declaration.name signature := by
  obtain ⟨_, covered, named⟩ :=
    input.exists_coveredModule inline callProfile module costs callees notExtern nodup distinct
  intro member mem
  obtain ⟨signature, signature_eq, declaration_eq, cost_eq, function_eq⟩ := named member mem
  exact ⟨signature, declaration_eq, function_eq, cost_eq, covered.coveredEntryRefines signature_eq⟩

end Input

end Closing

end CertiLean.EndToEnd
