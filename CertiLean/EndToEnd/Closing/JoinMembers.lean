/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinShapedReads
import CertiLean.Simulation.Concrete.Jump.MemberLet

/-!
# The closing theorem of a body with join points and calls of members of its module

`Closing.Input.CalleeEntryReady.joinMembersRefines_linked` extends the shaped join route with call
`let`s and field reads (`Closing.Input.CalleeEntryReady.joinShapedReadsRefines_linked`) by call
`let`s of members of a module `P` whose claims ask for parameter shapes (`JoinMemberCall`, over
the calls of members `MemberCalls` without claims). Its claim is `ScalarShapedCallRefines` at the
module `P`: the call runs in the model of the closed calls of `P` from every caller memory with
`ScalarHeapReady`, by `JoinedCallee.memberShapedRefines` at
`CalleeEntryReady.joinShapedCallsCallee`, with the closed calls of
`Closing.Input.closedCallsRefineAt_links`.
`Closing.Input.CalleeEntryReady.joinMembersRefines_header` is the same claim at the `let` check
that the kernel evaluates (`joinStepCheck`, `ScalarPrefix.readCheck` or `JoinMemberCall.check`).
Claim level (1), for every input, module, calls of members, shape context, claim context, list of
links, `let` check and body that the premises accept.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/--
**The closing theorem of a body with join points, object `cases`, calls of links, field reads and
calls of members (claim level 1).** For an input evaluated with the inline-closure header
(`inline`) with the entry facts `CalleeEntryReady`, a list `links` of names and Clight functions
with `Header.ExternLink` of each (`linked`), a module `P` of which no declaration is an extern of
the source model (`notExtern`) and calls of members `members` of `P` over the top-half primitives
with the partial applications at the arities of `P`, without claims (`MemberCalls … (fun _ => [])
false`), let the body have the facts `JoinShapedCallsBody shapes` at a `let` check `letCheck`
(`body`) and pass `JoinBodyReady.checkWith` at the heap-shape tests of `shapes` under the shape
signature of `members` (`shapedBody`), and let every `let` that `letCheck` accepts be a call `let`
of `P` over the lookup of `links` (`JoinCallStep`), a projection or unbox `let` (`JoinDataStep`),
a field read of `ScalarPrefix.readCheck` or a call `let` of a member over the call table of
`members` (`JoinMemberCall`) (`letSound`). Then, over `input.headerProgram inline` and
`input.headerRuntime inline`, for every claim context `claims`, the Clight function of the input
refines its body in the model of the closed calls of `P` over the top-half primitives
(`ScalarShapedCallRefines` at `P`): `JoinedCallee.memberShapedRefines` at
`CalleeEntryReady.joinShapedCallsCallee` and the closed calls of `closedCallsRefineAt_links`. The
declaration of `input` need not be one of `P`. For every such input, module, calls of members,
shape context, claim context, list of links, `let` check and body.
-/
theorem CalleeEntryReady.joinMembersRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {P : List (Decl .impure)} (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (members :
      MemberCalls (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) (fun _ => []) false)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P members.signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          letCheck [] input.code =
        true)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
          input.directContext input.function (fun name => links.lookup name) P declaration ∨
        JoinDataStep (input.headerProgram inline)
            Program.GeneratedMainInlineHeader.identifiers.projection declaration ∨
          ScalarPrefix.readCheck declaration = true ∨
            JoinMemberCall (input.headerProgram inline) input.directContext input.function P
              members.table members.signature shapes members.memberClaims declaration)
    (claims : ClaimContext) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      P input.function input.declaration input.code :=
  have : SameInput (input.headerProgram inline) input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).elim (fun call => .inl call.fap) fun rest =>
      rest.elim (fun data => .inr (data.shape.imp_right Or.inl)) fun rest => rest.elim
        (fun read => .inr (.inr (.inr (ScalarPrefix.readCheck_value read))))
        fun member => .inl member.fap)
    (input.headerProgram inline) (input.headerRuntime inline)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel (input.headerProgram inline) (input.headerRuntime inline))
        (clightContext := LP64ClightContext.context) callee.directContext
        callee.lowered.function := {
    code := callee.code
    lowered := callee.lowered
    continuation := .stop
    placement := callee.placement
    function_eq := rfl
    baseContext := callee.baseContext
    declaration := callee.declaration
    info := callee.info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := callee.functionInfo
    active := callee.active
    value_eq := callee.value
    emission := callee.functionEmission }
  let member :
      EmittedFunctionSectionMember input.resolved input.runtime callee.declaration
        callee.placement :=
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
  callee.memberShapedRefines (certified := input.programCertificate)
    (functionDeclaration := input.declaration)
    ⟨rfl, rfl, functionNames⟩ (Classical.choice input.headerCertificates.1)
    (Classical.choice input.headerCertificates.2)
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram input.programCertificate
      [] (input.inlineHeader_build_eq inline))
    rfl (GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline))
    functionNames rfl members letSound
    (input.closedCallsRefineAt_links inline notExtern linked) shapedBody claims

/--
**The closing theorem of a body with join points and calls of members, at the kernel's `let`
check (claim level 1).** `CalleeEntryReady.joinMembersRefines_linked` at the `let` check
`joinStepCheck` at the profile of the inline header over the arities of `P` and a call table
`module` over the lookup of `links`, or `ScalarPrefix.readCheck`, or `JoinMemberCall.check` at the
same profile over the call table, shape signature and parameter claims of `members`: each
accepted `let` is a `JoinCallStep` or `JoinDataStep` (`joinStepCheck_sound`), a field read, or a
`JoinMemberCall` (`JoinMemberCall.check_sound`). For every such input, module, calls of members,
shape context, claim context, list of links, call table and body.
-/
theorem CalleeEntryReady.joinMembersRefines_header (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {P : List (Decl .impure)} (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (members :
      MemberCalls (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection P
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) (fun _ => []) false)
    (module : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (body :
      input.JoinShapedCallsBody shapes fun declaration =>
        joinStepCheck
            (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
              (GlobalInfo.ofDecls P))
            module P input.directContext input.function declaration ||
          ScalarPrefix.readCheck declaration ||
          JoinMemberCall.check
            (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
              (GlobalInfo.ofDecls P))
            members.module P input.directContext input.function members.signature shapes
            members.memberClaims declaration)
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith P members.signature shapes true declaration.fvarId declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          (fun declaration =>
            joinStepCheck
                (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
                  (GlobalInfo.ofDecls P))
                module P input.directContext input.function declaration ||
              ScalarPrefix.readCheck declaration ||
              JoinMemberCall.check
                (BodyProfile.header input.programCertificate []
                  (input.inlineHeader_build_eq inline) (GlobalInfo.ofDecls P))
                members.module P input.directContext input.function members.signature shapes
                members.memberClaims declaration)
          [] input.code =
        true)
    (claims : ClaimContext) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      P input.function input.declaration input.code :=
  ready.joinMembersRefines_linked inline linked notExtern members body shapedBody
    (fun _ checked => ((Bool.or_eq_true _ _).mp checked).elim
      (fun rest => ((Bool.or_eq_true _ _).mp rest).elim
        (fun step => (joinStepCheck_sound step).imp id Or.inl) fun read => .inr (.inr (.inl read)))
      fun member => .inr (.inr (.inr (JoinMemberCall.check_sound member))))
    claims

end Input

end Closing

end CertiLean.EndToEnd
