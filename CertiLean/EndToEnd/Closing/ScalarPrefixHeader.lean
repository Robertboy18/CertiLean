/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureHeader
import CertiLean.EndToEnd.Closing.JoinedCalls
import CertiLean.EndToEnd.Closing.ScalarPrefix
import CertiLean.EndToEnd.Closing.ScalarShaped
import CertiLean.Tactic.Body.Profile

/-!
# Bodies with a prefix of join points and field reads at the inline-closure header

A body that `ScalarPrefix.check` accepts reads scalar and `usize` fields of its parameters
(`sproj`, `uproj`) between the join declarations of its prefix, and then runs as a body of the
join route. Over the checked program of an input evaluated with the inline-closure header
(`Input.headerProgram`), the scalar getters of the header are in the program
(`GetterMembers.ofProgram`), so `JoinedCallee.scalarPrefixCallRun` gives the call of the input's
Clight function from every caller memory that relates the scalar and `usize` areas of the
constructor objects of the source heap (`ScalarHeapReady`):

* `Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_linked`: for an input whose
  `CalleeEntryReady` holds and a list `links` of extern names with Clight functions
  (`Header.ExternLink`), if the body has the facts `ScalarPrefixBody` with a `let` check whose
  accepted `let`s are call `let`s over the lookup of `links` (`JoinCallStep`) or projection and
  unbox `let`s (`JoinDataStep`), the Clight function `input.function` refines the body in the
  model of the closed calls of the declaration (`ScalarShapedCallRefines`);
* `Closing.Input.CalleeEntryReady.scalarPrefixCallRefines_header`: the same with the `let`s of
  `joinStepCheck` at the profile `BodyProfile.header`, whose header certificates are all present.

Claim level (1), for every such input, list of links, call table and body.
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
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext)

namespace Closing

namespace Input

variable {input : Input}

/--
**A body with a prefix of join points and field reads refines under its closed calls at the
inline-closure header (claim level 1).** For an input evaluated with the inline-closure header
(`inline`) whose `CalleeEntryReady` holds and a list `links` of extern names with Clight
functions (`Header.ExternLink`): if the body has the facts `ScalarPrefixBody` with a `let` check
`extraCheck` whose accepted `let`s are call `let`s over the lookup of `links` or projection and
unbox `let`s (`extraSound`), and the arities `lineArity input.directContext`, and the header of the
input has the certificates of the specialized boxing helpers (`scalarBoxHeader`) and of
`lean_ctor_set` (`setterHeader`), then for every shape context `shapes` and claim context
`claims` the Clight function `input.function` refines the body in the model of the closed calls
of the declaration, from every caller memory with `ScalarHeapReady` (`ScalarShapedCallRefines`).
The callee is `CalleeEntryReady.scalarPrefixCallee`, its call is
`JoinedCallee.scalarPrefixCallRun`, whose box and constructor `let`s step by
`JoinLetStep.stepRecursive`, call `let`s by `JoinCallStep.stepRecursive` with the closed calls
of `Header.closedCallsRefine_externLinks`, and projection and unbox `let`s by
`JoinDataStep.stepRecursive`. For every such input, list of links and body.
-/
theorem CalleeEntryReady.scalarPrefixCallRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function (fun name => links.lookup name) [input.declaration]
          declaration ∨
        JoinDataStep (input.headerProgram inline)
          Program.GeneratedMainInlineHeader.identifiers.projection declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header)
    (shapes : ShapeContext) (claims : ClaimContext) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      [input.declaration] input.function input.declaration input.code := by
  haveI := input.sameInput_headerProgram inline
  intro arguments state entryState bodyState result typedArguments _ _ bound execution
  let callee := ready.scalarPrefixCallee body extraSound
    (fun _ step => step.elim (fun call => .inl call.fap) fun data =>
      .inr (data.shape.imp_right Or.inl))
    (contextCoversGlobals_of_functionArity rfl) (input.headerProgram inline)
    (input.headerRuntime inline)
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
  have boxHeader := Classical.choice input.headerCertificates.1
  obtain ⟨literalHeader⟩ := input.headerCertificates.2
  have includes := DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase
    (input.headerProgram inline) Program.GeneratedMainInlineHeader.identifiers.projection
  have compatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl
  have refined := Header.closedCallsRefine_externLinks input.programCertificate
    (input.headerProgram inline) rfl literalHeader (input.headerRuntime inline)
    Program.GeneratedMainInlineHeader.identifiers.projection linked ready.notExtern
  exact callee.scalarPrefixCallRun (certified := input.programCertificate)
    (functionDeclaration := input.declaration)
    (primitives := Source.Model.prims.closeCalls [input.declaration])
    (GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram input.programCertificate
      [] (input.inlineHeader_build_eq inline))
    rfl (GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline))
    functionNames rfl ⟨rfl, rfl, functionNames⟩ boxHeader literalHeader
    (callee.jumpStructural input.valid.translationUnit.envelope.functionSection member
      (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid)
    compatibility ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    (leaf := fun _ => False) (fun _ rejected => absurd rejected Bool.false_ne_true)
    (letStep := fun declaration => JoinLetStep declaration ∨
      (JoinCallStep (input.headerProgram inline)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function (fun name => links.lookup name) [input.declaration]
          declaration ∨
        JoinDataStep (input.headerProgram inline)
          Program.GeneratedMainInlineHeader.identifiers.projection declaration))
    (fun declaration accepted =>
      ((Bool.or_eq_true _ _).mp accepted).imp JoinLetStep.check_sound (extraSound declaration))
    (by
      intro _ _ _ _ _ impossible
      exact False.elim impossible)
    (by
      intro _ _ _ _ _ step preserves
      rcases step with joinStep | call | data
      · exact JoinLetStep.stepRecursive (certified := input.programCertificate)
          (functionDeclaration := input.declaration) includes.scalarBoxing includes.constructor
          scalarBoxHeader setterHeader rfl rfl functionNames
          { box := fun _ _ _ _ _ evaluation => evaluation
            unbox := fun _ _ _ _ _ evaluation => evaluation } rfl ⟨rfl, rfl, functionNames⟩
          boxHeader (fun _ _ _ _ evaluation => evaluation) joinStep preserves
      · exact JoinCallStep.stepRecursive (fun _ _ _ _ _ closed => closed) refined call preserves
      · exact JoinDataStep.stepRecursive functionNames compatibility
          { box := fun _ _ _ _ _ evaluation => evaluation
            unbox := fun _ _ _ _ _ evaluation => evaluation } data preserves)
    body.prefixBody bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter callee.directContext state) bound)
    execution

/-- `CalleeEntryReady.scalarPrefixCallRefines_linked` with the `let`s of `joinStepCheck` at the
profile `BodyProfile.header` of the build of the inline-closure header over a call table `module`
over the lookup of `links`, with the header certificates of the specialized boxing helpers and of
`lean_ctor_set` from the profile: the form certify uses, whose kernel decides the body check. For
every such input, list of links, call table and body. -/
theorem CalleeEntryReady.scalarPrefixCallRefines_header (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (module : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (body :
      input.ScalarPrefixBody
        (joinStepCheck
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          module [input.declaration] input.directContext input.function)
        (lineArity input.directContext))
    (shapes : ShapeContext) (claims : ClaimContext) :
    ScalarShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes claims
      [input.declaration] input.function input.declaration input.code :=
  ready.scalarPrefixCallRefines_linked inline linked (fun _ => joinStepCheck_sound) body
    (fun type => Classical.choice
      (((BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls [input.declaration])).scalarBoxHeader.get rfl).down type))
    (Classical.choice
      ((BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls [input.declaration])).setterHeader.get rfl).down)
    shapes claims

end Input

end Closing

end CertiLean.EndToEnd
