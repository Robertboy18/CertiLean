/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Callee
public import CertiLean.Simulation.Concrete.Jump.Data

/-!
# Bodies with join points and calls

The join route with steps (`Closing.Input.JoinStepsReady`) takes `box` and constructor `let`s
beside join points, jumps, `if`s on a byte and literal `let`s. This module adds the call `let`s
of `JoinCallStep`: full applications of functions other than the current one that the call table
of a validator profile accepts (`JoinCallStep.check`), and the projection and unbox `let`s of
`JoinDataStep` (`joinStepCheck` accepts both).

* `Closing.joinCallsBodyCheck`: the selection test of the route, with every full application of
  another function as a call `let`, and with the projection and unbox `let`s when `data` holds;
* `Closing.Input.joinCallCheck profile module`: `JoinCallStep.check` in the generated function of
  the declaration, under its emitter context, with the declaration alone as the module;
* `Closing.Input.CalleeEntryReady.joinDataModuleCallee`: the `JoinedModuleCallee` of a declaration
  whose extra `let`s are call `let`s or projection and unbox `let`s, in every checked program with
  the input of the declaration's program, every runtime with the data layers
  (`DataRuntimeIncludes`), and every module and function map;
* `Closing.Input.CalleeEntryReady.joinCallsModuleCallee`: that callee at the runtime of the closed
  theorems with the call `let`s of a call table;
* `Closing.Input.CalleeEntryReady.joinDataRefine_linked` and
  `Closing.Input.CalleeEntryReady.joinDataRefine_profile`: the Clight function `input.function`
  refines the body with the calls of the declaration closed (`ModuleCallRefinesAt`) in every such
  program and runtime, the second at a profile at the header of the input with the `let`s of
  `joinStepCheck`;
* `Closing.Input.CalleeEntryReady.joinCallsRefine_linked`: for an input whose `CalleeEntryReady`
  holds, a list `links` of extern names with Clight functions (`Header.ExternLink`), a profile at
  the runtime of the closed theorems and a call table over `input.linkedFunctions links`, if the
  body has the facts `JoinStepsBody` with the `let`s of `joinCallCheck` and the arities
  `lineArity input.directContext`, the Clight function `input.function` refines the body with
  the calls of the declaration closed (`CallRefines`);
* `Closing.Input.CalleeEntryReady.joinCallsRefine_profile`: the same at a profile at the header of
  the input that has the header certificates of the specialized boxing helpers and of
  `lean_ctor_set`;
* `Closing.Input.joinCallsEntryCheck` and `Closing.Input.of_joinCallsEntryCheck_of_evaluation_eq`:
  the entry checks of the route (`CalleeEntryReady`) and their soundness;
* `Closing.Input.joinStepsBodyWith extraCheck functionArity` and
  `Closing.Input.JoinStepsBody.of_check`: the Boolean check of `JoinStepsBody` and its
  soundness.

Compiler IR → C refinement, for every declaration, profile and call table.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

namespace Closing

/-- The selection test of the join route with call `let`s, which the interpreter runs before
the kernel checks the route: `JoinBodyReady.check` with no leaf and the `let` check that accepts
the steps of `JoinLetStep.check`, every full application of a function other than the current
one and, when `data` holds, every projection and unbox `let` (the `let`s of `JoinDataStep`, which
the kernel's `joinStepCheck` decides at the profile), and `joinLexicalCheck` over the arities
`lineArity directContext` from the parameters. -/
def joinCallsBodyCheck (directContext : Direct.Context) (returnType : Expr)
    (parameters : List (Param .impure)) (code : Code .impure) (data : Bool := false) : Bool :=
  JoinBodyReady.check directContext returnType (fun _ => false)
      (fun declaration => JoinLetStep.check declaration ||
        match declaration.value with
        | .fap name _ => directContext.currentFunction != name
        | .oproj .. | .unbox _ => data
        | _ => false) [] code &&
    joinLexicalCheck (joinTagRoot code) (lineArity directContext) (parameters.map (·.fvarId))
      (parameters.map (·.fvarId)) [] code

namespace Input

variable {input : Input}

variable (input) in
/-- The call `let` check of a declaration over the profile `profile` and the call table
`module`: `JoinCallStep.check` in the generated function `input.function` of the declaration,
under its emitter context, with the declaration alone as the module. -/
noncomputable def joinCallCheck {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (profile : BodyProfile input.program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule input.program functions) : LetDecl .impure → Bool :=
  JoinCallStep.check profile module [input.declaration] input.directContext input.function

/--
The module callee of a declaration with join points, call `let`s and projection and unbox `let`s,
in every checked program `program` with the input of `input.program` (`SameInput`), at every
runtime `runtime` with the data layers (`includes`) and projection identifiers `projectionIds`,
in every module `P` with every function map `functions`: for an input whose `CalleeEntryReady`
holds, if the body has the facts `JoinStepsBody` with a `let` check `extraCheck` whose accepted
`let`s are call `let`s (`JoinCallStep`) at the top-half primitives with the partial applications at
the arities of `P` or projection and unbox `let`s (`JoinDataStep`), and the arities
`lineArity input.directContext`, and the header of the input has the certificates of the
specialized boxing helpers (`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), the
declaration is a `JoinedModuleCallee` of `P` and `functions`:
`CalleeEntryReady.joinStepsModuleCallee`, whose call `let`s step by `JoinCallStep.stepRecursive`
and whose projection and unbox `let`s step by `JoinDataStep.stepRecursive`. For every program,
runtime, module, function map and body.
-/
noncomputable def CalleeEntryReady.joinDataModuleCallee (ready : input.CalleeEntryReady)
    {program : CheckedProgram} [SameInput program input.program]
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime program projectionIds)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep program (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
          input.directContext input.function functions P declaration ∨
        JoinDataStep program projectionIds declaration)
    (body : input.JoinStepsBody extraCheck (lineArity input.directContext))
    (lookup : functions input.declaration.name = some input.function)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header) :
    JoinedModuleCallee program runtime projectionIds P
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions input.declaration :=
  ready.joinStepsModuleCallee body extraSound
    (fun _ step => step.elim (fun call => .inl call.fap) fun data =>
      .inr (data.shape.imp_right Or.inl))
    (contextCoversGlobals_of_functionArity rfl) lookup (fun _ _ _ _ evaluation => evaluation)
    includes.scalarBoxing includes.constructor scalarBoxHeader setterHeader
    { box := fun _ _ _ _ _ evaluation => evaluation
      unbox := fun _ _ _ _ _ evaluation => evaluation } rfl
    (by
      intro _ closed refined functionNames _ _ _ _ _ step preserves
      rcases step with call | data
      · exact JoinCallStep.stepRecursive closed refined call preserves
      · exact JoinDataStep.stepRecursive functionNames
          (programNatLiteralTargetCompatibilityAtDeclaration (declaration := input.declaration)
            input.programCertificate rfl rfl)
          { box := fun _ _ _ _ _ evaluation => evaluation
            unbox := fun _ _ _ _ _ evaluation => evaluation } data preserves)

/--
The module callee of a declaration with join points and calls, in every module `P` with every
function map `functions`: for an input whose `CalleeEntryReady` holds, a profile `profile` at the
runtime of the closed theorems `EndToEnd.dispatcher input.program` with its projection
identifiers `EndToEnd.dispatcherIds` and the top-half primitives with the partial applications
at the arities of `P`, and a call table `module` over `functions` that maps the name of the
declaration to its function (`lookup`): if the body has the facts `JoinStepsBody` with the call
`let`s of `JoinCallStep.check profile module P` and the arities `lineArity input.directContext`,
and the header of the input has the certificates of the specialized boxing helpers
(`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), the declaration is a
`JoinedModuleCallee` of `P` and `functions`: `CalleeEntryReady.joinDataModuleCallee` with call
`let`s only. For every module, function map, profile and call table.
-/
noncomputable def CalleeEntryReady.joinCallsModuleCallee (ready : input.CalleeEntryReady)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds runtimeHeader
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (module : BodyModule input.program functions)
    (body :
      input.JoinStepsBody (JoinCallStep.check profile module P input.directContext input.function)
        (lineArity input.directContext))
    (lookup : functions input.declaration.name = some input.function)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header) :
    JoinedModuleCallee input.program (dispatcher input.program) dispatcherIds P
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions input.declaration :=
  ready.joinDataModuleCallee (dataRuntimeIncludes_dispatcher input.program)
    (fun _ checked => .inl (JoinCallStep.check_sound checked)) body lookup scalarBoxHeader
    setterHeader

/--
**A body with join points, call `let`s and projection and unbox `let`s refines under its closed
calls, linked with header-table functions (compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions
(`Header.ExternLink`), a checked program `program` with the input of `input.program`
(`SameInput`) and a runtime `runtime` with the data layers (`includes`) at the projection
identifiers `projectionIds`: if the body has the facts `JoinStepsBody` with a `let` check
`extraCheck` whose accepted `let`s are call `let`s over the function map
`input.linkedFunctions links` or projection and unbox `let`s (`extraSound`), and the arities
`lineArity input.directContext`, and the header of the input has the certificates of the
specialized boxing helpers (`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), then the
Clight function `input.function` refines the body with the calls of the declaration closed
(`ModuleCallRefinesAt`). The body refines as a module of one declaration
(`CalleeEntryReady.joinDataModuleCallee`), and `CalleeEntryReady.callRefines_of_bodiesRefine`
closes its calls. For every program, runtime, declaration and body.
-/
theorem CalleeEntryReady.joinDataRefine_linked (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {program : CheckedProgram} [SameInput program input.program]
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime program projectionIds)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep program
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function (input.linkedFunctions links) [input.declaration]
          declaration ∨
        JoinDataStep program projectionIds declaration)
    (body : input.JoinStepsBody extraCheck (lineArity input.directContext))
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header) :
    ModuleCallRefinesAt program runtime projectionIds [input.declaration] input.function
      input.declaration input.code :=
  ready.callRefines_of_bodiesRefine body.nonvoid linked
    (bodiesRefine_of_joinedCallees fun declaration member => by
      rw [List.mem_singleton] at member
      subst member
      exact ready.joinDataModuleCallee includes extraSound body
        (input.linkedFunctions_declaration links) scalarBoxHeader setterHeader)

/-- `CalleeEntryReady.joinDataRefine_linked` at a profile `profile` at the header of the input
with the `let`s of `joinStepCheck` over a call table `module`, with the header certificates of the
specialized boxing helpers and of `lean_ctor_set` from the profile: the form certify uses, whose
kernel decides the body check and that the profile has both certificates. For every program,
runtime, profile and call table. -/
theorem CalleeEntryReady.joinDataRefine_profile (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {program : CheckedProgram} [SameInput program input.program]
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime program projectionIds)
    (profile :
      BodyProfile program runtime projectionIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule program (input.linkedFunctions links))
    (body :
      input.JoinStepsBody
        (joinStepCheck profile module [input.declaration] input.directContext input.function)
        (lineArity input.directContext))
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true) :
    ModuleCallRefinesAt program runtime projectionIds [input.declaration] input.function
      input.declaration input.code :=
  ready.joinDataRefine_linked linked includes (fun _ => joinStepCheck_sound) body
    (fun type => Classical.choice ((profile.scalarBoxHeader.get boxes).down type))
    (Classical.choice (profile.setterHeader.get setter).down)

/--
**A body with join points and calls refines under its closed calls, linked with header-table
functions (compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, a list `links` of extern names with Clight functions
(`Header.ExternLink`), a profile `profile` at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with its projection identifiers `EndToEnd.dispatcherIds` and
the top-half primitives with the partial applications at the arities of the declaration, and a
call table `module` over the function map `input.linkedFunctions links`: if the body has the
facts `JoinStepsBody` with the call `let`s of `joinCallCheck profile module` and the arities
`lineArity input.directContext`, and the header of the input has the certificates of the
specialized boxing helpers (`scalarBoxHeader`) and of `lean_ctor_set` (`setterHeader`), then
the Clight function `input.function` refines the body with the calls of the declaration closed
(`CallRefines`): `CalleeEntryReady.joinDataRefine_linked` at that runtime with call `let`s only.
For every declaration, profile and call table.
-/
theorem CalleeEntryReady.joinCallsRefine_linked (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {runtimeHeader : Program.HeaderBoundary}
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds runtimeHeader
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (input.linkedFunctions links))
    (body :
      input.JoinStepsBody (input.joinCallCheck profile module) (lineArity input.directContext))
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context input.header type)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context input.header) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.joinDataRefine_linked linked (dataRuntimeIncludes_dispatcher input.program)
    (fun _ checked => .inl (JoinCallStep.check_sound checked)) body scalarBoxHeader setterHeader

/-- `CalleeEntryReady.joinCallsRefine_linked` at a profile at the header of the input, with the
header certificates of the specialized boxing helpers and of `lean_ctor_set` from the profile:
the form certify uses, whose kernel decides that the profile has both. -/
theorem CalleeEntryReady.joinCallsRefine_profile (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (profile :
      BodyProfile input.program (dispatcher input.program) dispatcherIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (module : BodyModule input.program (input.linkedFunctions links))
    (body :
      input.JoinStepsBody (input.joinCallCheck profile module) (lineArity input.directContext))
    (boxes : profile.scalarBoxHeader.isSome = true)
    (setter : profile.setterHeader.isSome = true) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.joinCallsRefine_linked linked profile module body
    (fun type => Classical.choice ((profile.scalarBoxHeader.get boxes).down type))
    (Classical.choice (profile.setterHeader.get setter).down)

variable (input) in
/-- The Boolean check of `JoinStepsBody extraCheck functionArity`, which the kernel evaluates:
`JoinBodyReady.check` with no leaf and the `let` check `JoinLetStep.check d || extraCheck d`,
`joinLexicalCheck` over `functionArity` from the parameters,
`unboxedCheck` and `nonvoidCheck`. -/
def joinStepsBodyWith (extraCheck : LetDecl .impure → Bool)
    (functionArity : Name → Option Nat) : Bool :=
  JoinBodyReady.check input.directContext input.declaration.type (fun _ => false)
      (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
      input.code &&
    joinLexicalCheck (joinTagRoot input.code) functionArity (input.parameters.map (·.fvarId))
      (input.parameters.map (·.fvarId)) [] input.code &&
    input.unboxedCheck && input.nonvoidCheck

/-- `joinStepsBodyWith` is sound: a body that it accepts has the facts `JoinStepsBody`. -/
theorem JoinStepsBody.of_check {extraCheck : LetDecl .impure → Bool}
    {functionArity : Name → Option Nat}
    (checked : input.joinStepsBodyWith extraCheck functionArity = true) :
    input.JoinStepsBody extraCheck functionArity := by
  simp only [joinStepsBodyWith, unboxedCheck, nonvoidCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨stepBody, lexical⟩, unboxed⟩, nonvoid⟩ := checked
  exact {
    stepBody
    lexical
    unboxed := of_decide_eq_true unboxed
    nonvoid := fun parameter member => by
      have passed := List.all_eq_true.mp nonvoid parameter member
      rw [Utf8.Expr.bytesIsVoid_eq] at passed
      simpa using passed }

variable (input) in
/-- The entry checks of the join route with call `let`s: the checks of `CalleeEntryReady`
(`of_calleeEntryChecks`), which the kernel evaluates on the input with the evaluation's
identifiers given by their digits; the body check `joinStepsBodyWith` runs on the
input itself, at the profile and the call table of the route. -/
def joinCallsEntryCheck : Bool :=
  input.isCode && input.functionCheck && input.calleeEntryCheck && input.namesCheck &&
    input.localNamesCheck && input.externNameCheck

/-- `joinCallsEntryCheck` is sound, with the check run on the input with an evaluation equal to
its own (`withEvaluation`). -/
theorem of_joinCallsEntryCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).joinCallsEntryCheck = true) :
    input.CalleeEntryReady := by
  rw [withEvaluation_eq] at checked
  simp only [joinCallsEntryCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨isCode, function⟩, entry⟩, names⟩, localNames⟩, externName⟩ := checked
  exact of_calleeEntryChecks input isCode function entry names localNames externName

end Input

end Closing

end CertiLean.EndToEnd
