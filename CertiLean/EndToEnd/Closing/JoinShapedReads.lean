/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinShapedCalls
import CertiLean.EndToEnd.Closing.ScalarPrefix
import CertiLean.EndToEnd.Closing.ScalarShaped
import CertiLean.Simulation.Concrete.Jump.ShapedReads

/-!
# The closing theorem of a body with join points, object `cases`, calls and field reads

`Closing.Input.CalleeEntryReady.joinShapedReadsRefines_linked` extends the shaped join route with
call `let`s (`Closing.Input.CalleeEntryReady.joinShapedStepsRefines_linked`) by the scalar and
`usize` field reads of `ScalarPrefix.readCheck` (`sproj`, `uproj`) inside the body, after its
join declarations and in the arms of its object `cases`. A field read needs the scalar areas of
the constructor objects of the source heap in the caller memory, so the claim is
`ScalarShapedCallRefines`: the call runs from every caller memory with `ScalarHeapReady`, by
`JoinedCallee.scalarHeapShapedRefines` at `CalleeEntryReady.joinShapedCallsCallee`, with the
closed calls of `Closing.Input.closedCallsRefineAt_links` and the shaped primitive calls of
`CallsShaped.prim`. Claim level (1), for every input, shape context, claim context, list of links,
`let` check and body that the premises accept; `CalleeEntryReady.joinShapedReadsRefines_header` is
it at the `let` check of the tactic, `joinStepCheck` or `ScalarPrefix.readCheck`.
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
**The closing theorem of a body with join points, object `cases`, calls and field reads (claim
level 1).** For an input evaluated with the inline-closure header (`inline`) with the entry facts
`CalleeEntryReady` and a list `links` of names and Clight functions with `Header.ExternLink` of
each (`linked`), let the body have the facts `JoinShapedCallsBody shapes` at a `let` check
`letCheck` (`body`), every `let` of which is a call `let` of the declaration's module over the
lookup of `links` at the top-half primitives with the partial applications of its arity
(`JoinCallStep`), a projection or unbox `let` at the projection identifiers of the generated-main
inline header (`JoinDataStep`) or a scalar or `usize` field read of `ScalarPrefix.readCheck`
(`letSound`). Then, over `input.headerProgram inline` and `input.headerRuntime inline`, for every
claim context `claims`, the Clight function of the input refines its body in the model of the
closed calls of the declaration over the top-half primitives, from typed arguments with the
parameter shapes of `shapes` and every caller memory with `ScalarHeapReady`
(`ScalarShapedCallRefines`): `JoinedCallee.scalarHeapShapedRefines` at
`CalleeEntryReady.joinShapedCallsCallee`, the closed calls of `closedCallsRefineAt_links`, the
shaped primitive calls of `CallsShaped.prim` and the object-tag layer `ObjectTagLayer.header`.
For every such input, shape context, claim context, list of links, `let` check and body.
-/
theorem CalleeEntryReady.joinShapedReadsRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function (fun name => links.lookup name) [input.declaration]
          declaration ∨
        JoinDataStep (input.headerProgram inline)
            Program.GeneratedMainInlineHeader.identifiers.projection declaration ∨
          ScalarPrefix.readCheck declaration = true)
    (claims : ClaimContext) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      [input.declaration] input.function input.declaration input.code :=
  have : SameInput (input.headerProgram inline) input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).imp JoinCallStep.fap fun rest =>
      rest.elim (fun data => data.shape.imp_right Or.inl) fun read =>
        .inr (.inr (ScalarPrefix.readCheck_value read)))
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
  callee.scalarHeapShapedRefines (certified := input.programCertificate)
    (functionDeclaration := input.declaration) (signature := ⟨fun _ => shapes, fun _ => none⟩)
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
    functionNames rfl letSound
    (input.closedCallsRefineAt_links inline
      (fun _ member => List.mem_singleton.1 member ▸ ready.notExtern) linked)
    (CallsShaped.prim fun _ _ => rfl) body.selfFree body.shapedBody claims

/-- **The closing theorem of a body with join points, object `cases`, calls and field reads at the
`let` check of the tactic (claim level 1).** `CalleeEntryReady.joinShapedReadsRefines_linked` at
the `let` check that takes a `let` of `joinStepCheck` at the profile `BodyProfile.header` of the
inline-closure header and a call table `module` over the lookup of `links` (`joinStepCheck_sound`)
or a field read of `ScalarPrefix.readCheck`. For every such input, shape context, claim context,
list of links, call table and body. -/
theorem CalleeEntryReady.joinShapedReadsRefines_header (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (module : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (body :
      input.JoinShapedCallsBody shapes fun declaration =>
        joinStepCheck
            (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
              (GlobalInfo.ofDecls [input.declaration]))
            module [input.declaration] input.directContext input.function declaration ||
          ScalarPrefix.readCheck declaration)
    (claims : ClaimContext) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      [input.declaration] input.function input.declaration input.code :=
  ready.joinShapedReadsRefines_linked inline linked body
    (fun _ checked => ((Bool.or_eq_true _ _).mp checked).elim
      (fun step => (joinStepCheck_sound step).imp id Or.inl) fun read => .inr (.inr read))
    claims

end Input

end Closing

end CertiLean.EndToEnd
