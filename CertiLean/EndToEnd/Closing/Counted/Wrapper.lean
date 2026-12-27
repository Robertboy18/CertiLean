/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Shaped
public import CertiLean.EndToEnd.Closing.Wrapper
public import CertiLean.Simulation.Concrete.Body.Counted.Validate

/-!
# The wrapper route over a body with object `cases` and increments

A wrapper `f` whose body is `let y := g arguments; return x` (for any local `x`) may call a body
`g` certified by the counted shaped validator (`CountedShapedCallRefines`: a
`CountedClightCallRun` at headroom `0` from arguments with the parameter shapes of `g`,
from every caller memory with `CountsReady 0`). The body of `f` is
a `ReadyCallee` of the module `[g]` (`CalleeBodyReady`), whose counted simulation at headroom `0`
(`CalleeBodyReadyAt.countedClightCallRun_zero`) takes the call of `g` as a counted run:

* `CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P function
  declaration code` is the claim (compiler IR → C refinement): `ShapedModuleCallRefines` with a
  `CountedClightCallRun` at headroom `0`; `CountedShapedCallRefines` is, by definition, its case
  `P = [declaration]`;
* `CountedShapedCallRefines.countedCallsRefine`: the typed calls of the shaped closed calls of
  `[g]` (`shapedClosedCalls`) are counted runs at headroom `0` (`CountedCallsRefine`) over a
  function map that takes the name of `g` to its function;
* `CountedShapedCallRefines.wrapper_of_readyCallee`: the lowered function of a `ReadyCallee` of
  the module `[g]` whose body is the wrapper, with arguments that fit the parameter shapes of `g`
  (`argumentsFit`), refines its body in the model of the closed calls of `[g]` from arguments with
  the parameter shapes of `callerShapes` (`CountedShapedModuleCallRefines`);
* `Closing.moduleFunctions_eq_none_of_prims_call`: no call of the top-half primitives answers a
  name that `moduleFunctions members` maps when no member is named by a modeled extern, the
  premise `primitiveCalls` of the wrapper at the function map of a module of inputs.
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

/--
`CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P function
declaration code`: for every list of arguments `arguments` with the generated types of the
parameters of `declaration` and the parameter shapes `shapes` claims, in the heap of a source
state `state`, every binding `entryState` of the parameters to
`arguments` in the frame `Source.Model.enter state` and every run of `code` from `entryState` to
`result` in `bodyState`, both in the model of the closed calls of the module `P` over
`primitives`, give a `CountedClightCallRun` of `function` at headroom `0` from the arguments of
the parameters that are not void (`nonvoidEntries`), from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
`declaration.type`: from every caller memory with `CountsReady 0`, to a memory with
`CountsReady 0`.
-/
def CountedShapedModuleCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (P : List (Decl .impure))
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls P)) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- The typed calls of `shapedClosedCalls primitives shapes declaration` are counted runs at
headroom `0` (`CountedCallsRefine`) over a call table `functions` that maps the name of
`declaration` to `function`, when `function` refines the body `code` of `declaration` with the
counts (`CountedShapedCallRefines`) and no primitive call answers a name that `functions`
maps. -/
theorem CountedShapedCallRefines.countedCallsRefine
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
      primitives.call name arguments state finalState result → functions name = none) :
    CountedCallsRefine program runtime projectionIds [declaration] functions 0
      (shapedClosedCalls primitives shapes declaration) := by
  intro name arguments state finalState result typedCall found mapped
  obtain ⟨typed, call, shaped, _⟩ := typedCall
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, rfl, body, bodyValue, entryState, bodyState, bound, execution, rfl⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · rw [List.mem_singleton] at member
    subst member
    cases Option.some.inj (lookup.symm.trans mapped)
    cases value.symm.trans bodyValue
    refine ⟨fun _ => rfl, ?_⟩
    exact CountedClightCallRun.mono
      (fun resultTyped _ => ⟨d, List.mem_singleton_self _, rfl, resultTyped⟩)
      (Nat.le_refl 0) (Nat.le_refl 0)
      (claim arguments state entryState bodyState result
        (typed d (List.mem_singleton_self _) rfl) shaped
        ((Source.bindParams_withCall
          (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [d])))
          (primitives.closeCalls [d]).call _ _ _).trans bound)
        execution)

/-- **A wrapper of a body with object `cases` and increments refines in the model of the closed
calls of the wrapped body, with the counts (compiler IR → C refinement).** Let `function` refine the body
`code` of `g` from arguments with the parameter shapes `calleeShapes` with the counts
(`CountedShapedCallRefines`), let `functions` map the name of `g` to `function` and no primitive
call answer a name that `functions` maps, and let `ready` be a `ReadyCallee` of `declaration` for
the module `[g]`, over a checked program assembled from its certificate, whose body is
`let y := g arguments; return x`, with arguments that fit the parameters of `g` from the shapes
`callerShapes` (`argumentsFit`). Then the lowered function of `ready` refines its body in the model
of the closed calls of `[g]`, from typed arguments with the parameter shapes of `callerShapes`,
from every caller memory with `CountsReady 0`
(`CountedShapedModuleCallRefines`): the counted simulation of the body at headroom `0`
(`CalleeBodyReadyAt.countedClightCallRun_zero`) under the shaped closed calls of `[g]`
(`exec_shapedClosedCalls_of_wrapper`), whose typed calls are counted runs
(`CountedShapedCallRefines.countedCallsRefine`); `[g]` has one declaration, so the calls from the
arguments that the C functions take, asked only when the callee has the name of a declaration of
`[g]` and another has a different name, are asked of none. -/
theorem CountedShapedCallRefines.wrapper_of_readyCallee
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
    (checkedProgramInput : program.input = certified.program)
    (ready :
      ReadyCallee certified program runtime projectionIds [g]
        (primitives.withPartialApply (GlobalInfo.ofDecls [g])) functions declaration)
    {decl : LetDecl .impure} {arguments : Array (Arg .impure)} {x : FVarId}
    (code_eq : ready.callee.code = .let decl (.return x))
    (call_eq : decl.value = .fap g.name arguments)
    (fit : argumentsFit callerShapes calleeShapes g.params.toList arguments.toList = true) :
    CountedShapedModuleCallRefines program runtime projectionIds primitives callerShapes [g]
      ready.callee.lowered.function declaration ready.callee.code := by
  intro values state entryState bodyState result typed shaped bound execution
  refine CountedClightCallRun.of_heapBelowNext fun below => ?_
  obtain ⟨callee, rfl, baseContext_eq, _, bodyReady⟩ := ready
  dsimp only at code_eq ⊢
  have invariant := HeapInvariant.bindParams_enter shaped below bound
  rw [code_eq] at execution
  have restricted := exec_shapedClosedCalls_of_wrapper call_eq fit invariant execution
  rw [← code_eq] at restricted
  exact CalleeBodyReadyAt.countedClightCallRun_zero checkedProgramInput
    (fun _ _ _ _ _ call => call.1) (claim.countedCallsRefine value lookup primitiveCalls) callee
    (fun ⟨_, caller, same⟩ ⟨_, member, named⟩ =>
      (named ((congrArg (·.name)
        ((List.mem_singleton.1 member).trans (List.mem_singleton.1 caller).symm)).trans same)).elim)
    baseContext_eq bodyReady typed
    ((Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
      (shapedClosedCalls primitives calleeShapes g) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
        (primitives.closeCalls [g]).call _ _ _).symm.trans bound))
    restricted

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing

/-- No call of the top-half primitives (`Source.Model.prims`) answers a name that
`moduleFunctions members` maps, when no member's declaration is named by a modeled extern. -/
theorem moduleFunctions_eq_none_of_prims_call {members : List Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    ∀ name arguments state finalState result,
      Source.Model.prims.call name arguments state finalState result →
        moduleFunctions members name = none :=
  fun _ _ _ _ _ primitive =>
    moduleFunctions_eq_none_of_mem_primNames notExtern (Source.Model.Prim.mem_primNames primitive)

end CertiLean.EndToEnd.Closing
