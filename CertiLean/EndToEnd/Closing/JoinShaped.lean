/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinedCallee
import CertiLean.EndToEnd.Closing.Shaped
import CertiLean.Simulation.Concrete.Jump.ShapedRun

/-!
# The closing theorem of a body with join points and object `cases`

The join route checks a body with join points whose `cases` are scalar; the shaped route checks
a body with object `cases` and no join point. This module joins the two: a body that
`JoinBodyReady.checkWith` accepts at the heap-shape tests of a shape context `shapes` (join
parameters without a claimed shape, `let`s that `letShapedWith` accepts with no call, object
`cases` on locals that `constructorShaped shapes` claims) and that passes the lexical check of
the join route.

* `Closing.joinShapedBodyCheck shapes directContext returnType parameters code`: that Boolean
  check of a body.
* `Closing.Input.JoinShapedBody shapes`, `Closing.Input.JoinShapedReady shapes`: the facts of the
  body (the check, at most `closureMaxArgs` parameters, none of the void type) and, with the entry
  facts `CalleeEntryReady`, the facts of the route; `Closing.Input.joinShapedCheck shapes` and
  `Closing.Input.of_joinShapedCheck` (and `Closing.Input.of_joinShapedCheck_of_evaluation_eq`,
  the form `certilean` uses): its Boolean check and the soundness of that check.
* `Closing.Input.JoinShapedReady.joinedCallee`: the `JoinedCallee` of such a declaration
  (`CalleeEntryReady.joinedCallee`), whose body readiness comes from `JoinBodyReady.checkWith_sound`
  at the empty invariant, where every invariant premise holds.
* `Closing.Input.JoinShapedReady.shapedCallRefines`: **the closing theorem (claim level 1).** For
  an input evaluated with the inline-closure header, over `input.headerProgram inline` and
  `input.headerRuntime inline`, the Clight function of the input refines its body in the model of
  the closed calls of the declaration over the top-half primitives (`ShapedCallRefines`):
  `JoinedCallee.shapedCallRefines` at the object-tag layer `ObjectTagLayer.header`.

For every declaration, shape context and body that the check accepts.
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

/-- The body check of the shaped join route at the shape context `shapes`:
`JoinBodyReady.checkWith` with join parameters that `shapes` does not claim, the `let`s that
`letShapedWith` accepts with no call, object `cases` on the locals of `constructorShaped shapes`,
no leaf and no other `let` step, and `joinLexicalCheck` from the parameters with the tags of
`joinTagRoot code` and no global arity. -/
def joinShapedBodyCheck (shapes : ShapeContext) (directContext : Direct.Context)
    (returnType : Expr) (parameters : List (Param .impure)) (code : Code .impure) : Bool :=
  JoinBodyReady.checkWith
      (fun declaration => declaration.params.toList.all fun parameter =>
        (shapes parameter.fvarId).isNone)
      (fun declaration =>
        letShapedWith [] ⟨fun _ => shapes, fun _ => none⟩ shapes false declaration.fvarId
          declaration.value)
      (constructorShaped shapes) directContext returnType (fun _ => false) (fun _ => false) []
      code &&
    joinLexicalCheck (joinTagRoot code) (fun _ => none) (parameters.map (·.fvarId))
      (parameters.map (·.fvarId)) [] code

namespace Input

variable {input : Input} {shapes : ShapeContext}

variable (input) in
/-- The readiness check of the shaped join route at `shapes`: the declaration has a body that
passes `joinShapedBodyCheck shapes`; the declaration has at most `closureMaxArgs` parameters,
none of the void type; and the checks of `CalleeEntryReady` (`of_calleeEntryChecks`). -/
def joinShapedCheck (shapes : ShapeContext) : Bool :=
  input.isCode &&
    joinShapedBodyCheck shapes input.directContext input.declaration.type input.parameters
      input.code &&
    input.unboxedCheck && input.nonvoidCheck && input.functionCheck && input.calleeEntryCheck &&
    input.namesCheck && input.localNamesCheck && input.externNameCheck

variable (input) in
/-- The body facts of the shaped join route at `shapes`: a body that `JoinBodyReady.checkWith`
accepts at the heap-shape tests of `shapes` (`shapedBody`) and that passes `joinLexicalCheck`
from the parameters (`lexical`), and at most `closureMaxArgs` parameters, none of them of the void
type. -/
structure JoinShapedBody (shapes : ShapeContext) : Prop where
  shapedBody :
    JoinBodyReady.checkWith
        (fun declaration => declaration.params.toList.all fun parameter =>
          (shapes parameter.fvarId).isNone)
        (fun declaration =>
          letShapedWith [] ⟨fun _ => shapes, fun _ => none⟩ shapes false declaration.fvarId
            declaration.value)
        (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
        (fun _ => false) [] input.code =
      true
  lexical :
    joinLexicalCheck (joinTagRoot input.code) (fun _ => none) (input.parameters.map (·.fvarId))
      (input.parameters.map (·.fvarId)) [] input.code = true
  unboxed : input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs
  nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false

variable (input) in
/-- The facts of the shaped join route at `shapes`: the entry facts of the validator route
(`CalleeEntryReady`, scalar or object parameters) and the body facts `JoinShapedBody shapes`. -/
structure JoinShapedReady (shapes : ShapeContext) : Prop extends input.CalleeEntryReady,
    input.JoinShapedBody shapes

/-- `joinShapedCheck` is sound. -/
theorem of_joinShapedCheck (checked : input.joinShapedCheck shapes = true) :
    input.JoinShapedReady shapes := by
  simp only [joinShapedCheck, joinShapedBodyCheck, unboxedCheck, nonvoidCheck,
    Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨isCode, ⟨shapedBody, lexical⟩⟩, unboxed⟩, nonvoid⟩, function⟩, entry⟩,
    names⟩, localNames⟩, externName⟩ := checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    shapedBody
    lexical
    unboxed := of_decide_eq_true unboxed
    nonvoid := fun parameter member => by
      have passed := List.all_eq_true.mp nonvoid parameter member
      rw [Utf8.Expr.bytesIsVoid_eq] at passed
      simpa using passed }

/-- `of_joinShapedCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`). -/
theorem of_joinShapedCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).joinShapedCheck shapes = true) :
    input.JoinShapedReady shapes := by
  have ready := of_joinShapedCheck checked
  rwa [withEvaluation_eq] at ready

/-- The callee of a declaration of the shaped join route: `CalleeEntryReady.joinedCallee` at the
facts of the body from `JoinBodyReady.checkWith_sound` at the empty invariant, no leaf and no
`let` step (`selfCallsReady_of_joinBodyReady`, `partialApplicationsReady_of_joinBodyReady`) and
from `joinLexicalCheck` (`codeReady_of_joinLexicalCheck_parameters`), with the globals of the
constructor tags of `joinTagRoot input.code`. -/
noncomputable def JoinShapedReady.joinedCallee (ready : input.JoinShapedReady shapes)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  have bodyReady :=
    JoinBodyReady.checkWith_sound (invariant := fun _ => False)
      (primitives := Source.Model.prims) (leaf := fun _ => False) (letStep := fun _ => False)
      (fun _ _ _ _ _ impossible => impossible.elim) (fun _ _ _ _ _ impossible => impossible.elim)
      (fun _ _ _ _ impossible => impossible.elim)
      (fun _ rejected => absurd rejected Bool.false_ne_true)
      (fun _ rejected => absurd rejected Bool.false_ne_true) [] _ ready.shapedBody
  have keep : (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      input.declaration.params.toList :=
    filter_nonvoid_of_nonvoid ready.nonvoid
  ready.toCalleeEntryReady.joinedCallee
    (selfCallsReady_of_joinBodyReady bodyReady fun _ impossible => impossible.elim)
    (PartialApplicationLocalReadiness.Environment.empty
      (partialApplicationsReady_of_joinBodyReady bodyReady fun _ impossible =>
        impossible.elim).2)
    (bodyGlobals (joinTagRoot input.code) fun _ => none)
    (Readiness.ContextCoversGlobals.ofConstructorTags _ _)
    (keep.symm ▸ codeReady_of_joinLexicalCheck_parameters bodyReady
      (fun _ impossible => impossible.elim) ready.lexical)
    program runtime

/--
**The closing theorem of a body with join points and object `cases` (claim level 1).** For an
input evaluated with the inline-closure header (`inline`) whose declaration is on the shaped join
route at the shape context `shapes` (`JoinShapedReady shapes`), over `input.headerProgram inline`
and `input.headerRuntime inline`, the Clight function of the input refines its body in the model
of the closed calls of the declaration over the top-half primitives, from typed arguments with the
parameter shapes of `shapes` (`ShapedCallRefines`):
`JoinedCallee.shapedCallRefines` at `JoinShapedReady.joinedCallee` and the object-tag layer
`ObjectTagLayer.header`. For every such declaration, shape context and body.
-/
theorem JoinShapedReady.shapedCallRefines (inline : input.inlineClosure = true)
    (ready : input.JoinShapedReady shapes) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code :=
  have : SameInput (input.headerProgram inline) input.program := ⟨rfl⟩
  let callee := ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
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
  callee.shapedCallRefines (certified := input.programCertificate)
    (functionDeclaration := input.declaration) ready.shapedBody
    input.valid.translationUnit.envelope.functionSection
    ⟨input.declaration_mem, callee.info, callee.context_eq, callee.functionInfo, callee.active,
      callee.value, callee.functionEmission⟩
    (fun boxed => Nat.not_lt.mpr ready.unboxed boxed.1) ready.nonvoid ⟨rfl, rfl, functionNames⟩
    (Classical.choice input.headerCertificates.1) (Classical.choice input.headerCertificates.2)
    (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
      input.programCertificate rfl rfl)
    ⟨rfl⟩ (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    functionNames

end Input

end Closing

end CertiLean.EndToEnd
