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
  `checkScalarCasesWith` with that call check, with the claim `CoveredScalarJoinsEntryRefines`.
* `Closing.Input.coveredJoinsMembersRefinesAt` and
  `Closing.Input.coveredScalarJoinsMembersRefinesWithAt`: the same claims for a body that passes
  the checks at `boxes` (`checkCoveredJoinsOnAt`, `checkScalarCasesOnAt`), whose reset blocks may
  hold tagged box `let`s when `boxes = true`; the two claims above are their case `boxes = false`.
* `Closing.Input.coveredJoinsMembersPresentRefinesAt` and
  `Closing.Input.coveredScalarJoinsMembersPresentRefinesWithAt`: the same claims without `nonvoid`,
  `CoveredJoinsPresentEntryRefines` and `CoveredScalarJoinsPresentEntryRefines`, at the arguments of
  the parameters that are not void; the `At` claims above are their corollaries when the
  parameters are not void.
* `Closing.Input.MembersReadyAt`, `Closing.Input.MembersReady` and
  `Closing.Input.coveredMembersModule`: the premises of the claims other than the check of the body
  (`MembersReady` adds `nonvoid` to `MembersReadyAt`), and from them the covered module of the input
  and its members and the call check of the call table, which the claims take.
  `Closing.Input.coveredMembersModuleAt` gives them from the premises one by one, without `unboxed`
  and `nonvoid`.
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
route with join points (`ready`) and its entry takes its arguments unboxed (`unboxed`); no
declaration of the input and the members is named by a modeled extern (`notExtern`), their names are
distinct (`nodup`) and the parameter names of each are distinct (`distinct`). These are the premises
of `coveredJoinsMembersPresentRefinesAt` other than `checked`.
-/
structure MembersReadyAt (input : Input) (inline : input.inlineClosure = true)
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
  /-- No modeled extern names a declaration of the input and the members. -/
  notExtern : ∀ member ∈ input :: members, member.declaration.name ∉ Source.primNames
  /-- The names of the declarations are distinct. -/
  nodup : ((input :: members).map (·.declaration.name)).Nodup
  /-- The parameter names of each declaration are distinct. -/
  distinct : ∀ member ∈ input :: members,
    (member.declaration.params.toList.map (·.fvarId.name)).Nodup

/--
**The premises of the claims of a body that calls the members of its module, with parameters that
are not void.** The premises `MembersReadyAt` and the parameters of the input are not void
(`nonvoid`). These are the premises of `coveredJoinsMembersRefines` other than `checked`.
-/
structure MembersReady (input : Input) (inline : input.inlineClosure = true)
    (members : List Input) extends MembersReadyAt input inline members where
  /-- The parameters are not void. -/
  nonvoid : input.nonvoidCheck = true

/--
**The module of an input in front of the members it calls is covered, at the premises one by one.**
At the premises of `MembersReady` but `unboxed` and `nonvoid`, which the module does not use (a
profile `callProfile`, a call table `module`, costs `costs`, the callees `callees`, the line
readiness `ready`, `notExtern`, `nodup` and `distinct`): some signatures cover the module of the
input's and the members' declarations, and the call check `BodyModule.coveredCallAt` of `module` at
the emitter context and the function of the input is `CoveredCallsChecked` at the joined callee of
the input and those signatures (`CoveredModule.exists_of_header`, `CoveredModule.cons`,
`BodyModule.coveredCallsCheckedAt`).
-/
theorem coveredMembersModuleAt (input : Input) (inline : input.inlineClosure = true)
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
    (ready : input.JoinLineCalleeReady)
    (notExtern : ∀ member ∈ input :: members, member.declaration.name ∉ Source.primNames)
    (nodup : ((input :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ input :: members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ signatures : Name → Option (CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerRuntime inline)),
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
          (input.declaration :: members.map Input.declaration) signatures ∧
        CoveredCallsChecked
          (ready.joinedCallee (input.headerProgram inline)
            (input.headerRuntime inline)).directContext
          (ready.joinedCallee (input.headerProgram inline)
            (input.headerRuntime inline)).lowered.function signatures
          (module.coveredCallAt callProfile (members.map Input.declaration)
            input.directContext input.function costs) := by
  haveI := input.sameInput_headerProgram inline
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
  obtain ⟨⟨callProfile, module, costs, callees, ready, -, notExtern, nodup, distinct⟩, -⟩ := facts
  exact input.coveredMembersModuleAt inline callProfile module costs callees ready notExtern nodup
    distinct

/--
**A body whose object `cases` arms may declare reset blocks and that calls the members of its
module has the covered claim from the arguments its C function takes, for all programs.** The
premises of `coveredJoinsMembersRefinesAt` but `nonvoid`, for a body that passes
`checkCoveredJoinsOnAt boxes` (whose reset blocks may hold tagged box `let`s when `boxes = true`):
the declaration of the input has the claim `CoveredJoinsPresentEntryRefines` at its function, cost
`budget`, the shapes `layoutsOf` and the field layouts `fieldLayoutsOf` in the module of the
input's and the members' declarations: the C function is called on the arguments at the parameters
that are not void. The covered module and its call check come from `coveredMembersModuleAt`, and
`coveredJoinsModuleRefinesAt` at the joined callee `JoinLineCalleeReady.joinedCallee` of the input
gives the claim.
-/
theorem coveredJoinsMembersPresentRefinesAt (input : Input) (inline : input.inlineClosure = true)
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
    {boxes : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOnAt boxes input.directContext
        (module.coveredCallAt callProfile (members.map Input.declaration) input.directContext
          input.function costs) true true budget shaped layoutsOf fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code = true)
    (notExtern : ∀ member ∈ input :: members, member.declaration.name ∉ Source.primNames)
    (nodup : ((input :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ input :: members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf := by
  haveI := input.sameInput_headerProgram inline
  obtain ⟨signatures, covered, calls⟩ := input.coveredMembersModuleAt inline callProfile module
    costs callees ready notExtern nodup distinct
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  exact input.coveredJoinsModuleRefinesAt inline covered
    (by rw [List.map_cons, List.map_map]; exact nodup) callee rfl (List.mem_cons_self ..)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true unboxed) boxed.1)
    calls checked (notExtern input (List.mem_cons_self ..))
    inputs initialMemory room typed fits fieldsFit argumentShapes argumentFields unshared casted

section Members

variable (input : Input) (inline : input.inlineClosure = true)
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
    (nonvoid : input.nonvoidCheck = true)

include inline callProfile module costs callees ready unboxed nonvoid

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
`checkCoveredJoinsOnAt boxes` (whose reset blocks may hold tagged box `let`s when `boxes = true`)
with the call check `BodyModule.coveredCallAt` of `module` at the emitter
context and the function of the input, `resetCalls = true`, `whole = true`, the layouts `layoutsOf`
and the field layouts `fieldLayoutsOf`, at its owned parameters with no selected arm, within
`budget` (`checked`), no declaration of the input and the members is named by a modeled extern
(`notExtern`), their names are distinct (`nodup`) and the parameter names of each are distinct
(`distinct`): the declaration of the input has the claim `CoveredJoinsEntryRefines` at its
function, cost `budget`, the shapes `layoutsOf` and the field layouts `fieldLayoutsOf` in the
module of the input's and the members' declarations. It is `coveredJoinsMembersPresentRefinesAt`
with `CoveredJoinsEntryRefinesAt.of_nonvoid`: without a void parameter, the C function takes all
the arguments.
-/
theorem coveredJoinsMembersRefinesAt {boxes : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkCoveredJoinsOnAt boxes input.directContext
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
      budget layoutsOf fieldLayoutsOf :=
  (input.coveredJoinsMembersPresentRefinesAt inline callProfile module costs callees ready unboxed
    checked notExtern nodup distinct).of_nonvoid (nonvoid_of_nonvoidCheck nonvoid)

/-- `coveredJoinsMembersRefinesAt` at `boxes = false`: a body that passes `checkCoveredJoinsOn`
with the call check of the call table has the claim `CoveredJoinsEntryRefines`. -/
theorem coveredJoinsMembersRefines {fuel budget : Nat} {shaped : List FVarId}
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
      budget layoutsOf fieldLayoutsOf :=
  input.coveredJoinsMembersRefinesAt inline callProfile module costs callees ready unboxed nonvoid
    (boxes := false) checked notExtern nodup distinct

end Members

/--
**A body with scalar field reads before its join points that calls the members of its module has
the covered claim from the arguments its C function takes, for all programs.** As
`coveredJoinsMembersPresentRefinesAt`, at its premises `facts` (`MembersReadyAt`), for a body that
passes `checkScalarCasesOnAt boxes … resetCalls` (whose reset blocks may hold tagged box `let`s
when `boxes = true`) at the field layouts `fieldLayoutsOf` with the call check
`BodyModule.coveredCallAt` of the call table (`checked`): the declaration of the input has the claim
`CoveredScalarJoinsPresentEntryRefines` at its function, cost `budget`, the shapes `layoutsOf` and
the field layouts `fieldLayoutsOf` in the module of the input's and the members' declarations: the
C function is called on the arguments at the parameters that are not void. The covered module and
its call check come from `coveredMembersModuleAt`, and `coveredScalarJoinsModuleRefinesWithAt` at
the joined callee of the input gives the claim.
-/
theorem coveredScalarJoinsMembersPresentRefinesWithAt (input : Input)
    (inline : input.inlineClosure = true) {members : List Input}
    (facts : input.MembersReadyAt inline members) {boxes resetCalls arms : Bool}
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarCasesOnAt boxes input.directContext
        (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
          input.directContext input.function facts.costs) resetCalls budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code arms = true) :
    CoveredScalarJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf := by
  haveI := input.sameInput_headerProgram inline
  obtain ⟨signatures, covered, calls⟩ := input.coveredMembersModuleAt inline facts.callProfile
    facts.module facts.costs facts.callees facts.ready facts.notExtern facts.nodup facts.distinct
  let callee := facts.ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  intro inputs initialMemory headroom room typed fits fieldsFit argumentShapes argumentFields
    unshared casted
  exact input.coveredScalarJoinsModuleRefinesWithAt inline covered
    (by rw [List.map_cons, List.map_map]; exact facts.nodup) callee rfl (List.mem_cons_self ..)
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true facts.unboxed) boxed.1)
    calls checked (facts.notExtern input (List.mem_cons_self ..)) inputs initialMemory room typed
    fits fieldsFit argumentShapes argumentFields unshared casted

/--
**A body with scalar field reads before its join points that calls the members of its module has
the covered claim, for all programs.** As `coveredJoinsMembersRefines`, at its premises `facts`
(`MembersReady`), for a body that passes `checkScalarCasesOnAt boxes … resetCalls` at the field
layouts `fieldLayoutsOf` with the call check `BodyModule.coveredCallAt` of the call table
(`checked`): the declaration of the input has the claim `CoveredScalarJoinsEntryRefines` at its
function, cost `budget`, the shapes `layoutsOf` and the field layouts `fieldLayoutsOf` in the
module of the input's and the members' declarations. From
`coveredScalarJoinsMembersPresentRefinesWithAt`: without a void parameter, the C function takes all the arguments (`nonvoidEntries_of_nonvoid`).
-/
theorem coveredScalarJoinsMembersRefinesWithAt (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (facts : input.MembersReady inline members)
    {boxes resetCalls arms : Bool}
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarCasesOnAt boxes input.directContext
        (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
          input.directContext input.function facts.costs) resetCalls budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code arms = true) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf := by
  have claim := input.coveredScalarJoinsMembersPresentRefinesWithAt inline facts.toMembersReadyAt
    checked
  have keep : ∀ {α : Type}, (nonvoidEntries input.declaration.params.toList : List α → List α) =
      nonvoidEntries [] :=
    funext fun _ => nonvoidEntries_of_nonvoid (nonvoid_of_nonvoidCheck facts.nonvoid)
  rw [CoveredScalarJoinsPresentEntryRefines, CoveredScalarJoinsEntryRefinesAt, keep (α := Value),
    keep (α := (clightModel (input.headerProgram inline) (input.headerRuntime inline)).Value)]
    at claim
  exact claim

/-- `coveredScalarJoinsMembersRefinesWithAt` at `boxes = false`: a body that passes
`checkScalarCasesOn` with the call check of the call table has the claim
`CoveredScalarJoinsEntryRefines`. -/
theorem coveredScalarJoinsMembersRefinesWith (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (facts : input.MembersReady inline members)
    {resetCalls arms : Bool}
    {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    (checked :
      checkScalarCasesOn input.directContext
        (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
          input.directContext input.function facts.costs) resetCalls budget shaped layoutsOf
        fieldLayoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] fuel input.code arms = true) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf :=
  input.coveredScalarJoinsMembersRefinesWithAt inline facts (boxes := false) checked

end Closing.Input

end CertiLean.EndToEnd
