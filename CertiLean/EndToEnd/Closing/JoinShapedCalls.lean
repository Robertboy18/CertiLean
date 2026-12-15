/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinShaped
import CertiLean.EndToEnd.Closing.ShapedLinked
import CertiLean.Simulation.Concrete.Jump.ShapedCallsRun
import CertiLean.Tactic.Body.Profile

/-!
# The closing theorem of a body with join points, object `cases` and call `let`s

The shaped join route (`Closing.Input.JoinShapedReady`) takes a body with join points and object
`cases` whose `let`s call no function. This module adds the call `let`s of other functions and the
projection and unbox `let`s: a
body that `JoinBodyReady.checkWith` accepts at the heap-shape tests of a shape context `shapes`
with call `let`s (`letShapedWith [input.declaration] ... true`) and the `let` check `letCheck`,
that applies no function named as the declaration, and that passes the lexical check of the join
route over the arities of the emitter context.

* `Closing.Input.JoinShapedCallsBody shapes letCheck`: those facts of the body, with at most
  `closureMaxArgs` parameters, none of the void type.
* `Closing.Input.joinShapedCallsBodyWith shapes letCheck` and
  `Closing.Input.JoinShapedCallsBody.of_check` (and
  `Closing.Input.JoinShapedCallsBody.of_check_of_evaluation_eq`, the form `certilean` uses):
  its Boolean check and the soundness of that check.
* `Closing.Input.CalleeEntryReady.joinShapedCallsCallee`: the `JoinedCallee` of such a
  declaration, when every `let` that `letCheck` accepts is a full application of a function other
  than the current one, an object field, an unbox or a scalar or `usize` field read.
* `Closing.Input.CalleeEntryReady.joinShapedStepsRefines_linked`: **the closing theorem (claim
  level 1)** at every `let` check whose `let`s are call `let`s over the lookup of a list of
  header-row and conversion links at the top-half primitives (`JoinCallStep`) or projection and
  unbox `let`s at the projection identifiers of the generated-main inline header
  (`JoinDataStep`): `JoinedCallee.shapedStepsRefines`, whose closed calls refine over the links
  (`Header.closedCallsRefine_externLinks`) and whose primitive calls are shaped
  (`CallsShaped.prim`).
* `Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`: the closing theorem at the `let`
  check `joinStepCheck` of the profile `BodyProfile.header` of the inline-closure header and a call
  table over the lookup of the links (`joinStepCheck_sound`), the one `certilean` states.

For every declaration, shape context, list of links, call table and body that the checks accept.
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

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

variable (input) in
/-- The body facts of the shaped join route with call `let`s at `shapes` and the `let` check
`letCheck`: a body that `JoinBodyReady.checkWith` accepts at the heap-shape tests of `shapes`, with
the call `let`s of `letShapedWith [input.declaration] ⟨fun _ => shapes, fun _ => none⟩ shapes true`
and the `let` steps of `letCheck` (`shapedBody`), in which no `let` applies a function named as
the declaration (`selfFree`), that passes `joinLexicalCheck` from the parameters over the arities
`lineArity` of the emitter context (`lexical`), and at most `closureMaxArgs` parameters, none of
them of the void type. -/
structure JoinShapedCallsBody (shapes : ShapeContext) (letCheck : LetDecl .impure → Bool) :
    Prop where
  shapedBody :
    JoinBodyReady.checkWith
        (fun declaration => declaration.params.toList.all fun parameter =>
          (shapes parameter.fvarId).isNone)
        (fun declaration =>
          letShapedWith [input.declaration] ⟨fun _ => shapes, fun _ => none⟩ shapes true
            declaration.fvarId declaration.value)
        (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
        letCheck [] input.code =
      true
  selfFree :
    letsAll
        (fun declaration =>
          match declaration.value with
          | .fap name _ => name != input.declaration.name
          | _ => true)
        input.code =
      true
  lexical :
    joinLexicalCheck (joinTagRoot input.code) (lineArity input.directContext)
      (input.parameters.map (·.fvarId)) (input.parameters.map (·.fvarId)) [] input.code = true
  unboxed : input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs
  nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false

variable (input) in
/-- The Boolean check of `JoinShapedCallsBody shapes letCheck`, which the kernel evaluates:
`JoinBodyReady.checkWith` at the heap-shape tests of `shapes` with call `let`s and the `let` check
`letCheck`, `letsAll` of the `let`s that apply no function named as the declaration,
`joinLexicalCheck` from the parameters over `lineArity`, `unboxedCheck` and `nonvoidCheck`. -/
def joinShapedCallsBodyWith (shapes : ShapeContext) (letCheck : LetDecl .impure → Bool) : Bool :=
  JoinBodyReady.checkWith
      (fun declaration => declaration.params.toList.all fun parameter =>
        (shapes parameter.fvarId).isNone)
      (fun declaration =>
        letShapedWith [input.declaration] ⟨fun _ => shapes, fun _ => none⟩ shapes true
          declaration.fvarId declaration.value)
      (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
      letCheck [] input.code &&
    letsAll
      (fun declaration =>
        match declaration.value with
        | .fap name _ => name != input.declaration.name
        | _ => true)
      input.code &&
    joinLexicalCheck (joinTagRoot input.code) (lineArity input.directContext)
      (input.parameters.map (·.fvarId)) (input.parameters.map (·.fvarId)) [] input.code &&
    input.unboxedCheck && input.nonvoidCheck

/-- `joinShapedCallsBodyWith` is sound: a body that it accepts has the facts
`JoinShapedCallsBody`. -/
theorem JoinShapedCallsBody.of_check {letCheck : LetDecl .impure → Bool}
    (checked : input.joinShapedCallsBodyWith shapes letCheck = true) :
    input.JoinShapedCallsBody shapes letCheck := by
  simp only [joinShapedCallsBodyWith, unboxedCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨shapedBody, selfFree⟩, lexical⟩, unboxed⟩, nonvoid⟩ := checked
  exact ⟨shapedBody, selfFree, lexical, of_decide_eq_true unboxed, nonvoid_of_nonvoidCheck nonvoid⟩

/-- `joinShapedCallsBodyWith` is sound, with the check run on the input with an evaluation equal
to the input's (`withEvaluation`), the form `certilean` evaluates in the kernel. -/
theorem JoinShapedCallsBody.of_check_of_evaluation_eq {letCheck : LetDecl .impure → Bool}
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked :
      (input.withEvaluation evaluation evaluation_eq).joinShapedCallsBodyWith shapes letCheck =
        true) :
    input.JoinShapedCallsBody shapes letCheck := by
  have body := JoinShapedCallsBody.of_check checked
  rwa [withEvaluation_eq] at body

/-- The callee of a declaration with the entry facts `CalleeEntryReady` and the body facts
`JoinShapedCallsBody shapes letCheck`, in which every `let` that `letCheck` accepts is a full
application of a function other than the current one, an object field, an unbox or a scalar or
`usize` field read (`letShape`):
`CalleeEntryReady.joinedCallee` at the facts of the body from `JoinBodyReady.checkWith_sound` at
the empty invariant, where every invariant premise holds, and from `joinLexicalCheck`
(`codeReady_of_joinLexicalCheck_parameters`), with the globals of the constructor tags of
`joinTagRoot input.code` and the arities `lineArity` of the emitter context. -/
noncomputable def CalleeEntryReady.joinShapedCallsCallee (ready : input.CalleeEntryReady)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letShape : ∀ declaration, letCheck declaration = true →
      (∃ name arguments, declaration.value = .fap name arguments ∧
        name ≠ input.directContext.currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  have bodyReady :=
    JoinBodyReady.checkWith_sound (invariant := fun _ => False)
      (primitives := Source.Model.prims) (leaf := fun _ => False)
      (letStep := fun declaration =>
        (∃ name arguments, declaration.value = .fap name arguments ∧
          name ≠ input.directContext.currentFunction) ∨
        (∃ index objectId, declaration.value = .oproj index objectId) ∨
        (∃ valueId, declaration.value = .unbox valueId) ∨
        (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
        ∃ index objectId, declaration.value = .uproj index objectId)
      (fun _ _ _ _ _ impossible => impossible.elim) (fun _ _ _ _ _ impossible => impossible.elim)
      (fun _ _ _ _ impossible => impossible.elim)
      (fun _ rejected => absurd rejected Bool.false_ne_true) letShape [] _ body.shapedBody
  have stepShapes := fun (declaration : LetDecl .impure)
      (step : (∃ name arguments, declaration.value = .fap name arguments ∧
          name ≠ input.directContext.currentFunction) ∨
        (∃ index objectId, declaration.value = .oproj index objectId) ∨
        (∃ valueId, declaration.value = .unbox valueId) ∨
        (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
        ∃ index objectId, declaration.value = .uproj index objectId) =>
    Or.inr (step.imp (fun ⟨name, arguments, shape, _⟩ => ⟨name, arguments, shape⟩) id)
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList :=
    filter_nonvoid_of_nonvoid body.nonvoid
  ready.joinedCallee
    (selfCallsReady_of_joinBodyReady bodyReady fun _ step => .inr step)
    (PartialApplicationLocalReadiness.Environment.empty
      (partialApplicationsReady_of_joinBodyReady bodyReady stepShapes).2)
    (bodyGlobals (joinTagRoot input.code) (lineArity input.directContext))
    (contextCoversGlobals_of_functionArity rfl)
    (keep.symm ▸ codeReady_of_joinLexicalCheck_parameters bodyReady stepShapes body.lexical)
    program runtime

/--
**The closing theorem of a body with join points, object `cases`, call `let`s and projection and
unbox `let`s (claim level 1).** For an input evaluated with the inline-closure header (`inline`)
with the entry facts `CalleeEntryReady` and a list `links` of names and Clight functions with
`Header.ExternLink` of each (`linked`), let the body have the facts `JoinShapedCallsBody shapes`
at a `let` check `letCheck` (`body`), every `let` of which is a call `let` of the declaration's
module over the lookup of `links` at the top-half primitives with the partial applications of its
arity (`JoinCallStep`) or a projection or unbox `let` at the projection identifiers of the
generated-main inline header (`JoinDataStep`) (`letSound`). Then, over
`input.headerProgram inline` and `input.headerRuntime inline`, the Clight function of the input
refines its body in the model of the closed calls of the declaration over the top-half
primitives, from typed arguments with the parameter shapes of `shapes` (`ShapedCallRefines`):
`JoinedCallee.shapedStepsRefines` at
`CalleeEntryReady.joinShapedCallsCallee`, the closed calls of
`Header.closedCallsRefine_externLinks`, the shaped primitive calls of `CallsShaped.prim` (no
primitive claims a result shape) and the object-tag layer `ObjectTagLayer.header`. For every such
input, shape context, list of links, `let` check and body.
-/
theorem CalleeEntryReady.joinShapedStepsRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function (fun name => links.lookup name) [input.declaration]
          declaration ∨
        JoinDataStep (input.headerProgram inline)
          Program.GeneratedMainInlineHeader.identifiers.projection declaration) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code :=
  have : SameInput (input.headerProgram inline) input.program := ⟨rfl⟩
  let callee := ready.joinShapedCallsCallee body
    (fun _ checked => (letSound _ checked).imp JoinCallStep.fap fun data =>
      data.shape.imp_right Or.inl)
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
  have literalHeader := Classical.choice input.headerCertificates.2
  callee.shapedStepsRefines (certified := input.programCertificate)
    (functionDeclaration := input.declaration) (signature := ⟨fun _ => shapes, fun _ => none⟩)
    letSound
    (Header.closedCallsRefine_externLinks input.programCertificate (input.headerProgram inline)
      rfl literalHeader (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection linked ready.notExtern)
    (CallsShaped.prim fun _ _ => rfl) body.selfFree
    input.valid.translationUnit.envelope.functionSection
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr body.unboxed boxed.1) body.nonvoid ⟨rfl, rfl, functionNames⟩
    (Classical.choice input.headerCertificates.1) literalHeader
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    functionNames body.shapedBody

/-- **The closing theorem of a body with join points, object `cases`, call `let`s and projection
and unbox `let`s at the `let` check of the tactic (claim level 1).**
`CalleeEntryReady.joinShapedStepsRefines_linked` at the `let` check `joinStepCheck` of the profile
`BodyProfile.header` of the inline-closure header and a call table `module` over the lookup of
`links`, whose `let`s are call `let`s or projection and unbox `let`s (`joinStepCheck_sound`). For
every such input, shape context, list of links, call table and body. -/
theorem CalleeEntryReady.joinShapedDataRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (module : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (body :
      input.JoinShapedCallsBody shapes
        (joinStepCheck
          (BodyProfile.header input.programCertificate [] (input.inlineHeader_build_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          module [input.declaration] input.directContext input.function)) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code :=
  ready.joinShapedStepsRefines_linked inline linked body fun _ checked =>
    joinStepCheck_sound checked

end Input

end Closing

end CertiLean.EndToEnd
