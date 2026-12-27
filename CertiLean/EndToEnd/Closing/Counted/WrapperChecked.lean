/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Wrapper
public import CertiLean.Simulation.Concrete.Heap.ShapedCalls

/-!
# The wrapper route over a body accepted by the shape checker

`CountedShapedCallRefines.wrapper_of_readyCallee` takes a wrapper whose body is
`let y := g arguments; return x`. A body that binds values before its call of `g`, such as the
literal `0` of `lastOr xs 0`, is not of that form. When the body of `g` passes the shape checker
(`checkModule [g] signature`) and the body of the wrapper passes it at the shapes of the caller
(`codeShapeOk [g] signature callerShapes`), every run of the wrapper makes its calls of `g` on
arguments with the parameter shapes of `g` (`HeapInvariant.exec_shapedCalls`), so the counted
claim of `g` applies at each of them:

* `CountedShapedCallRefines.countedShapedCallsRefine`: the typed calls of the closed calls of
  `[g]` on arguments with the parameter shapes that a signature claims for `g` (`shapedCalls`) are
  counted runs at headroom `0` (`CountedCallsRefine`) over a function map that takes the name of
  `g` to its function;
* `CountedShapedCallRefines.checkedWrapper_of_readyCallee`: the lowered function of a
  `ReadyCallee` of the module `[g]` whose body passes the shape checker refines its body in the
  model of the closed calls of `[g]` from arguments with the parameter shapes of `callerShapes`
  (`CountedShapedModuleCallRefines`, compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- The typed calls of the closed calls of `[declaration]` on arguments with the parameter shapes
of `signature` (`shapedCalls`) are counted runs at headroom `0` (`CountedCallsRefine`) over a call
table `functions` that maps the name of `declaration` to `function`, when `function` refines the
body `code` of `declaration` with the counts from the shapes `shapes` that `signature` claims for
it (`CountedShapedCallRefines`) and no primitive call answers a name that `functions` maps. -/
theorem CountedShapedCallRefines.countedShapedCallsRefine
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (claim :
      CountedShapedCallRefines program runtime projectionIds primitives shapes function
        declaration code)
    (value : declaration.value = .code code)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none)
    {signature : ShapeSignature} (locals_eq : signature.locals declaration.name = shapes) :
    CountedCallsRefine program runtime projectionIds [declaration] functions 0
      (shapedCalls [declaration] signature (primitives.closeCalls [declaration]).call) := by
  intro name arguments state finalState result typedCall target mapped
  obtain ⟨typed, call, shaped, below⟩ := typedCall
  rcases Source.closedCall_cases call with primitive | ⟨d, member, rfl, -⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · rw [List.mem_singleton] at member
    subst member
    have parameters : ParametersShaped shapes state.heap d.params.toList arguments := by
      rw [← locals_eq]
      exact shaped d (List.mem_singleton_self _) rfl
    exact claim.countedCallsRefine value lookup primitiveCalls _ _ _ _ _
      ⟨typed, call, parameters, below⟩ target mapped

/-- **A wrapper accepted by the shape checker over a body with object `cases` and increments
refines in the model of the closed calls of the wrapped body, with the counts (compiler IR → C refinement).**
Let `function` refine the body `code` of `g` from arguments with the parameter shapes
`calleeShapes` with the counts (`CountedShapedCallRefines`), let `functions` map the name of `g` to
`function` and no primitive call answer a name that `functions` maps, let the primitives with the
partial applications of `[g]` have the concrete literal and boxing relations and the calls of
`primitives` be shaped under `signature` (`primitivesShaped`), let the body of `g` pass the shape
checker under `signature` (`moduleChecked`), which claims `calleeShapes` for `g`, and let `ready` be
a `ReadyCallee` of `declaration` for the module `[g]`, over a checked program assembled from its
certificate, whose body passes the shape checker at the shapes `callerShapes` (`checked`). Then
the lowered function of `ready` refines its body in the model of the closed calls of `[g]`, from
typed arguments with the parameter shapes of `callerShapes`,
from every caller memory with `CountsReady 0` (`CountedShapedModuleCallRefines`): the
counted simulation of the body at headroom `0` (`CalleeBodyReadyAt.countedClightCallRun_zero`)
under the closed calls of `[g]` on shaped arguments (`HeapInvariant.exec_shapedCalls`), whose
typed calls are counted runs (`CountedShapedCallRefines.countedShapedCallsRefine`); `[g]` has one
declaration, so the calls from the arguments that the C functions take, asked only when the callee
has the name of a declaration of `[g]` and another has a different name, are asked of none. -/
theorem CountedShapedCallRefines.checkedWrapper_of_readyCallee
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {calleeShapes callerShapes : ShapeContext} {function : Clight.Function}
    {g declaration : Decl .impure} {code : Code .impure}
    (claim :
      CountedShapedCallRefines program runtime projectionIds primitives calleeShapes function g
        code)
    (value : g.value = .code code)
    {functions : Name → Option Clight.Function}
    (lookup : functions g.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none)
    (literal :
      Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls [g]))
        RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
    {signature : ShapeSignature}
    (primitivesShaped : CallsShaped [g] signature primitives.call)
    (moduleChecked : checkModule [g] signature = true)
    (locals_eq : signature.locals g.name = calleeShapes)
    (checkedProgramInput : program.input = certified.program)
    (ready :
      ReadyCallee certified program runtime projectionIds [g]
        (primitives.withPartialApply (GlobalInfo.ofDecls [g])) functions declaration)
    {resultShape : Option ObjectShape}
    (checked : codeShapeOk [g] signature callerShapes resultShape ready.callee.code = true) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives callerShapes [g]
      ready.callee.lowered.function declaration ready.callee.code := by
  intro values state entryState bodyState result typed shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  obtain ⟨callee, rfl, baseContext_eq, _, bodyReady⟩ := ready
  dsimp only at checked ⊢
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := primitives.closeCalls [g]) literal
      ⟨boxing.box, boxing.unbox⟩
      (closedCall_callsShaped literal boxing primitivesShaped (checkModule_sound moduleChecked))
      execution checked (HeapInvariant.bindParams_enter shaped below bound)
  exact CalleeBodyReadyAt.countedClightCallRun_zero checkedProgramInput
    (fun _ _ _ _ _ call => call.1)
    (claim.countedShapedCallsRefine value lookup primitiveCalls locals_eq) callee
    (fun ⟨_, caller, same⟩ ⟨_, member, named⟩ =>
      (named ((congrArg (·.name)
        ((List.mem_singleton.1 member).trans (List.mem_singleton.1 caller).symm)).trans same)).elim)
    baseContext_eq bodyReady typed
    ((Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
      (shapedCalls [g] signature (primitives.closeCalls [g]).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
        (primitives.closeCalls [g]).call _ _ _).symm.trans bound))
    restricted

end CertiLean.CompCert.V318.Concrete.Runtime
