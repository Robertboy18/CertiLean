/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredJoinsEntry
import CertiLean.EndToEnd.Closing.CoveredScalarJoinsEntry
import CertiLean.Simulation.Concrete.Body.CoveredCallAt

/-!
# The covered claim of a body with reset blocks that calls the members of its module

* `Closing.Input.coveredJoinsMembersRefines`: for an input evaluated with the inline-closure header
  whose body is of the line route with join points, and whose body passes `checkCoveredJoins` with
  the call check of a call table over the members of a module of inputs whose own bodies pass the
  covered check (`BodyModule.coveredCallAt` at the emitter context and the function of the input),
  the declaration of the input has the claim `CoveredJoinsEntryRefines` in the module of the input's
  and the members' declarations. The call-free claim (`Closing.Input.coveredJoinsEntryRefines`) is
  the same claim at the module of one declaration.
* `Closing.Input.coveredScalarJoinsMembersRefinesWith`: the same for a body that passes
  `checkScalarJoinsWith` with that call check, with the claim `CoveredScalarJoinsEntryRefines`.
* `Closing.Input.MembersReady` and `Closing.Input.coveredMembersModule`: the premises of both claims
  other than the check of the body, and from them the covered module of the input and its members
  and the call check of the call table, which both claims take.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace Closing.Input

/--
**The premises of the claims of a body that calls the members of its module, other than its check.**
For an input evaluated with the inline-closure header (`inline`) and the members `members`: a
profile `callProfile` of the header (over the primitives with the partial applications at the
arities of the input and the members), a call table `module` over the functions of the members,
costs `costs`, and per member a generated callee with the member's declaration, the base context of
the input and the member's function, whose body passes `checkCoveredBody` with the call check of
`module` within a budget at most the member's cost (`callees`); the body of the input is of the line
route with join points (`ready`), its entry takes its arguments unboxed (`unboxed`) and its
parameters are not void (`nonvoid`); no declaration of the input and the members is named by a
modeled extern (`notExtern`), their names are distinct (`nodup`) and the parameter names of each are
distinct (`distinct`). These are the premises of `coveredJoinsMembersRefines` other than `checked`.
-/
structure MembersReady (input : Input) (inline : input.inlineClosure = true)
    (members : List Input) where
  /-- The profile of the header. -/
  callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
    Program.GeneratedMainInlineHeader.identifiers.projection input.header
    (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
  /-- The call table over the functions of the members. -/
  module : BodyModule (input.headerProgram inline) (moduleFunctions members)
  /-- The costs of the members. -/
  costs : Name → Nat
  /-- The generated callees of the members, whose bodies pass the covered check. -/
  callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
      (input.headerRuntime inline),
    callee.declaration = member.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      moduleFunctions members member.declaration.name = some callee.lowered.function ∧
      ∃ fuel budget, budget ≤ costs member.declaration.name ∧
        checkCoveredBody callee.directContext
          (module.coveredCall callProfile (members.map Input.declaration) callee costs)
          fuel budget (CertiLean.Runtime.ownedArguments
            (member.declaration.params.toList.map (·.borrow))
            (member.declaration.params.toList.map (·.fvarId))) callee.code = true
  /-- The body of the input is of the line route with join points. -/
  ready : input.JoinLineCalleeReady
  /-- The entry takes its arguments unboxed. -/
  unboxed : input.unboxedCheck = true
  /-- The parameters are not void. -/
  nonvoid : input.nonvoidCheck = true
  /-- No modeled extern names a declaration of the input and the members. -/
  notExtern : ∀ member ∈ input :: members, member.declaration.name ∉ Source.primNames
  /-- The names of the declarations are distinct. -/
  nodup : ((input :: members).map (·.declaration.name)).Nodup
  /-- The parameter names of each declaration are distinct. -/
  distinct : ∀ member ∈ input :: members,
    (member.declaration.params.toList.map (·.fvarId.name)).Nodup

/--
**The module of an input in front of the members it calls is covered, with the call check of its
call table.** At the premises `facts` (`MembersReady`) of an input and the members `members`: some
signatures cover the module of the input's and the members' declarations, and the call check
`BodyModule.coveredCallAt` of the call table at the emitter context and the function of the input
is `CoveredCallsChecked` at the joined callee of the input and those signatures
(`CoveredModule.exists_of_header`, `CoveredModule.cons`, `BodyModule.coveredCallsCheckedAt`).
-/
theorem coveredMembersModule (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (facts : input.MembersReady inline members) :
    ∃ signatures : Name → Option (CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerRuntime inline)),
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
          (input.declaration :: members.map Input.declaration) signatures ∧
        CoveredCallsChecked
          (facts.ready.joinedCallee (input.headerProgram inline)
            (input.headerRuntime inline)).directContext
          (facts.ready.joinedCallee (input.headerProgram inline)
            (input.headerRuntime inline)).lowered.function signatures
          (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
            input.directContext input.function facts.costs) := by
  haveI := input.sameInput_headerProgram inline
  obtain ⟨callProfile, module, costs, callees, ready, -, -, notExtern, nodup, distinct⟩ := facts
  obtain ⟨signatures, covered, named, onlyMembers⟩ := CoveredModule.exists_of_header
    (P := members.map Input.declaration) input.programCertificate []
    (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)) callProfile module
    costs
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees member inMembers)
    (by rw [List.map_map]; exact (List.nodup_cons.mp nodup).2)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern member (List.mem_cons_of_mem _ inMembers)
        (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct member (List.mem_cons_of_mem _ inMembers))
  have fresh : ∀ name signature, signatures name = some signature →
      input.declaration.name ≠ name := by
    intro name signature some_eq same
    obtain ⟨⟨d, mem, d_named⟩, -⟩ := onlyMembers name signature some_eq
    obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
    exact (List.nodup_cons.mp nodup).1
      (List.mem_map.mpr ⟨member, inMembers, d_named.trans same.symm⟩)
  have covers : ∀ name function, moduleFunctions members name = some function →
      CountedSignature.functions signatures name = some function := by
    intro name function lookup
    obtain ⟨d, mem, rfl⟩ := moduleFunctions_mapped lookup
    obtain ⟨signature, signature_eq, -, -, functions_eq⟩ := named d mem
    unfold CountedSignature.functions
    rw [signature_eq]
    exact congrArg some (Option.some.inj (functions_eq.symm.trans lookup))
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  have calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures
      (module.coveredCallAt callProfile (members.map Input.declaration) input.directContext
        input.function costs) :=
    BodyModule.coveredCallsCheckedAt covers covered.declaration_eq
      (fun name signature some_eq => (onlyMembers name signature some_eq).2)
  exact ⟨signatures, covered.cons input.declaration fresh, calls⟩

/--
**A body whose object `cases` arms may declare reset blocks and that calls the members of its
module has the covered claim, for all programs.** For an input evaluated with the inline-closure
header (`inline`), a profile `callProfile` of the header (over the primitives with the partial
applications at the arities of the input and the members), a call table `module` over the
functions of the members `members`, costs `costs`, and per member a generated callee with the
member's declaration, the base context of the input and the member's function, whose body passes
`checkCoveredBody` with the call check of `module` within a budget at most the member's cost
(`callees`): when the body of the input is of the line route with join points (`ready`), its entry
takes its arguments unboxed (`unboxed`), its parameters are not void (`nonvoid`), its body passes
`checkCoveredJoinsOn` with the call check `BodyModule.coveredCallAt` of `module` at the emitter
context and the function of the input, `resetCalls = true`, `whole = true`, the layouts `layoutsOf`
and the field layouts `fieldLayoutsOf`, at its owned parameters with no selected arm, within
`budget` (`checked`), no declaration of the input and the members is named by a modeled extern
(`notExtern`), their names are distinct (`nodup`) and the parameter names of each are distinct
(`distinct`): the declaration of the input has the claim `CoveredJoinsEntryRefines` at its
function, cost `budget`, the shapes `layoutsOf` and the field layouts `fieldLayoutsOf` in the
module of the input's and the members' declarations. The members' covered signatures
(`CoveredModule.exists_of_header`) map no other name, so the module with the input in front is
covered (`CoveredModule.cons`); the call check is `CoveredCallsChecked`
(`BodyModule.coveredCallsCheckedAt`); `coveredJoinsModuleRefines` at the
joined callee `JoinLineCalleeReady.joinedCallee` of the input gives the claim.
-/
theorem coveredJoinsMembersRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input}
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration))))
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
    (ready : input.JoinLineCalleeReady) (unboxed : input.unboxedCheck = true)
    (nonvoid : input.nonvoidCheck = true) {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOn input.directContext
        (module.coveredCallAt callProfile (members.map Input.declaration) input.directContext
          input.function costs) true true budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true)
    (notExtern : ∀ member ∈ input :: members, member.declaration.name ∉ Source.primNames)
    (nodup : ((input :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ input :: members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf := by
  haveI := input.sameInput_headerProgram inline
  obtain ⟨signatures, covered, calls⟩ := input.coveredMembersModule inline
    ⟨callProfile, module, costs, callees, ready, unboxed, nonvoid, notExtern, nodup, distinct⟩
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  exact input.coveredJoinsModuleRefines inline covered
    (by rw [List.map_cons, List.map_map]; exact nodup) callee rfl (List.mem_cons_self ..)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1)
    (nonvoid_of_nonvoidCheck nonvoid) calls checked (notExtern input (List.mem_cons_self ..))
    inputs initialMemory room typed fits fieldsFit argumentShapes argumentFields unshared casted

/--
**A body with scalar field reads before its join points that calls the members of its module has
the covered claim, for all programs.** As `coveredJoinsMembersRefines`, at its premises `facts`
(`MembersReady`), for a body that passes `checkScalarJoinsWith … resetCalls` with the call check
`BodyModule.coveredCallAt` of the call table (`checked`): the declaration of the input has the claim
`CoveredScalarJoinsEntryRefines` at its function, cost `budget` and the shapes `layoutsOf` in the
module of the input's and the members' declarations, from `coveredMembersModule` and
`coveredScalarJoinsModuleRefinesWith` at the joined callee of the input.
-/
theorem coveredScalarJoinsMembersRefinesWith (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (facts : input.MembersReady inline members) {resetCalls : Bool}
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    (checked :
      checkScalarJoinsWith input.directContext
        (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
          input.directContext input.function facts.costs) resetCalls budget shaped layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf := by
  haveI := input.sameInput_headerProgram inline
  obtain ⟨signatures, covered, calls⟩ := input.coveredMembersModule inline facts
  let callee := facts.ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes unshared casted
  exact input.coveredScalarJoinsModuleRefinesWith inline covered
    (by rw [List.map_cons, List.map_map]; exact facts.nodup) callee rfl (List.mem_cons_self ..)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true facts.unboxed) boxed.1)
    (nonvoid_of_nonvoidCheck facts.nonvoid) calls checked
    (facts.notExtern input (List.mem_cons_self ..)) inputs initialMemory room typed fits fieldsFit
    argumentShapes unshared casted

end Closing.Input

end CertiLean.EndToEnd
