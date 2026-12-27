/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Shaped.Module

/-!
# The wrapper route: a body that calls a shaped body and then returns a local value

A wrapper `f` whose body is `let y := g arguments; return x` (for any local `x`), for a body `g`
certified by the shaped validator (`ShapedCallRefines`, which needs the parameter shapes of `g`
at the entry), is not a `ReadyCallee` callee of the
module knot (`lower_refines_of_callsRefine`): that knot asks every member to refine on every typed
argument.
This file closes the wrapper by restricting the closed calls of `[g]` to shaped arguments:

* `shapedClosedCalls primitives shapes g`: the closed calls of `[g]` whose arguments have the
  parameter shapes of `shapes` in a heap below its allocation frontier;
  `ShapedCallRefines.callsRefine`: their typed calls refine (`CallsRefine`) over a function map
  that takes the name of `g` to its function;
* `moduleShapedCalls primitives shapes P g` and `exec_moduleShapedCalls_of_wrapper`: at every
  module `P`, a run of the wrapper body in the model of the closed calls of `P` from a state with
  the shape invariant (`HeapInvariant`) of `callerShapes`, whose arguments fit the parameter
  shapes `calleeShapes` of `g` (`argumentsFit`, decided by the kernel; `argumentsFit_sound`), is a
  run under the closed calls of `P` of the name of `g` on arguments with those shapes;
  `exec_shapedClosedCalls_of_wrapper`: at `[g]`, a run under `shapedClosedCalls`;
* `ShapedCallRefines.wrapper` and `ShapedCallRefines.wrapper_of_readyCallee`: the lowered function
  of the wrapper, a `ModuleCallee` or `ReadyCallee` of the module `[g]`, refines its body in the
  model of the closed calls of `[g]` from arguments with the parameter shapes of `callerShapes`
  (`ShapedModuleCallRefines`, compiler IR → C refinement);
* `Closing.Input.wrapperCallRefines`: the same claim for an input evaluated with the
  inline-closure header, from the claim of the input `member` of `g`.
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

/-- The closed calls of `[declaration]` over `primitives` whose arguments have the parameter
shapes that `shapes` claims, in a heap below its allocation frontier. -/
def shapedClosedCalls (primitives : Runtime.Primitives) (shapes : ShapeContext)
    (declaration : Decl .impure) :
    Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop :=
  fun name arguments state finalState result =>
    (primitives.closeCalls [declaration]).call name arguments state finalState result ∧
      ParametersShaped shapes state.heap declaration.params.toList arguments ∧
        state.HeapBelowNext

/-- The typed calls of `shapedClosedCalls primitives shapes declaration` refine over a call table
`functions` that maps the name of `declaration` to `function`, when `function` refines
the body `code` of `declaration` (`ShapedCallRefines`) and no primitive call answers a name that
`functions` maps. -/
theorem ShapedCallRefines.callsRefine
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (claim :
      ShapedCallRefines program runtime projectionIds primitives shapes function declaration
        code)
    (value : declaration.value = .code code)
    {functions : Name → Option Clight.Function}
    (lookup : functions declaration.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none) :
    CallsRefine program runtime projectionIds [declaration] functions
      (shapedClosedCalls primitives shapes declaration) := by
  intro name arguments state finalState result typedCall found mapped
  obtain ⟨typed, call, shaped, below⟩ := typedCall
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, rfl, body, bodyValue, entryState, bodyState, bound, execution, rfl⟩
  · rw [primitiveCalls _ _ _ _ _ primitive] at mapped
    cases mapped
  · rw [List.mem_singleton] at member
    subst member
    cases Option.some.inj (lookup.symm.trans mapped)
    cases value.symm.trans bodyValue
    refine ⟨fun _ => rfl, ?_⟩
    exact (claim arguments state entryState bodyState result
      (typed d (List.mem_singleton_self _) rfl) shaped
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [d])))
        (primitives.closeCalls [d]).call _ _ _).trans bound)
      execution).mono fun resultTyped _ => ⟨d, List.mem_singleton_self _, rfl, resultTyped⟩

/-- The closed calls of the module `P` over `primitives` of the name of `declaration`, whose
arguments have the parameter shapes of `declaration` that `shapes` claims, in a heap below its
allocation frontier. -/
def moduleShapedCalls (primitives : Runtime.Primitives) (shapes : ShapeContext)
    (P : List (Decl .impure)) (declaration : Decl .impure) :
    Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop :=
  fun name arguments state finalState result =>
    (primitives.closeCalls P).call name arguments state finalState result ∧
      name = declaration.name ∧
        ParametersShaped shapes state.heap declaration.params.toList arguments ∧
          state.HeapBelowNext

/-- A run of a body `let y := g arguments; return x` in the model of the closed calls of the
module `P`, from a state with the shape invariant of `callerShapes` whose arguments fit the
parameters of `g` (`argumentsFit`), is a run under the closed calls of `P` of the name of `g` on
arguments with the parameter shapes of `g` (`moduleShapedCalls`). -/
theorem exec_moduleShapedCalls_of_wrapper {primitives : Runtime.Primitives}
    {callerShapes calleeShapes : ShapeContext} {P : List (Decl .impure)} {g : Decl .impure}
    {decl : LetDecl .impure} {arguments : Array (Arg .impure)} {x : FVarId}
    {state : Runtime.State} {joins : JoinEnv} {result : Runtime.Value}
    {bodyState : Runtime.State}
    (value : decl.value = .fap g.name arguments)
    (fit : argumentsFit callerShapes calleeShapes g.params.toList arguments.toList = true)
    (invariant : HeapInvariant callerShapes state)
    (execution : Exec (Runtime.model (primitives.closeCalls P)) joins state
      (.let decl (.return x)) (.returned result bodyState)) :
    Exec (Source.withCall (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (moduleShapedCalls primitives calleeShapes P g)) joins state (.let decl (.return x))
      (.returned result bodyState) := by
  obtain ⟨state', called, evaluation, next⟩ :=
    (Exec.let_iff _ _ _ _ _ _).1 execution
  obtain ⟨returnedValue, read, returned⟩ := (Exec.return_iff _ _ _ _ _).1 next
  obtain ⟨rfl, rfl⟩ := ExecResult.returned.inj returned
  rw [value] at evaluation
  have inversion : ∀ {rt : RuntimeModel} {state state' : rt.State} {type : Expr} {name : Name}
      {arguments : Array (Arg .impure)} {value : rt.Value},
      EvalLet rt state type (.fap name arguments) state' value →
      ∃ values, EvalArgs rt state arguments.toList values ∧ rt.call name values state state' value
  | _, _, _, _, _, _, _, .fullApply evaluated call => ⟨_, evaluated, call⟩
  obtain ⟨values, evaluated, call⟩ := inversion evaluation
  refine (Exec.let_iff _ _ _ _ _ _).2 ⟨state', called, ?_, (Exec.return_iff _ _ _ _ _).2
    ⟨_, read, rfl⟩⟩
  rw [value]
  exact .fullApply
    (Source.evalArgs_withCall (rt := Runtime.model (primitives.closeCalls P)) evaluated)
    ⟨call, rfl, argumentsFit_sound (primitives := primitives.closeCalls P) invariant fit evaluated,
      invariant.heapBelowNext⟩

/-- A run of a body `let y := g arguments; return x` in the model of the closed calls of `[g]`,
from a state with the shape invariant of `callerShapes` whose arguments fit the parameters of `g`
(`argumentsFit`), is a run under the shaped closed calls of `[g]` (`shapedClosedCalls`). -/
theorem exec_shapedClosedCalls_of_wrapper {primitives : Runtime.Primitives}
    {callerShapes calleeShapes : ShapeContext} {g : Decl .impure} {decl : LetDecl .impure}
    {arguments : Array (Arg .impure)} {x : FVarId} {state : Runtime.State} {joins : JoinEnv}
    {result : Runtime.Value} {bodyState : Runtime.State}
    (value : decl.value = .fap g.name arguments)
    (fit : argumentsFit callerShapes calleeShapes g.params.toList arguments.toList = true)
    (invariant : HeapInvariant callerShapes state)
    (execution : Exec (Runtime.model (primitives.closeCalls [g])) joins state
      (.let decl (.return x)) (.returned result bodyState)) :
    Exec (Source.withCall (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
        (shapedClosedCalls primitives calleeShapes g)) joins state (.let decl (.return x))
      (.returned result bodyState) :=
  Source.exec_mono
    (rt := Source.withCall (Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
      (moduleShapedCalls primitives calleeShapes [g] g))
    (c := shapedClosedCalls primitives calleeShapes g) (fun _ _ _ _ _ call => ⟨call.1, call.2.2⟩)
    (exec_moduleShapedCalls_of_wrapper value fit invariant execution)

/-- **A wrapper of a shaped body refines in the model of the closed calls of the wrapped body
(compiler IR → C refinement).** Let `function` refine the body `code` of `g` from arguments with the parameter
shapes `calleeShapes` (`ShapedCallRefines`), let `functions` map the name of `g` to `function` and
no primitive call answer a name that `functions` maps, and let `wrapper` be a `ModuleCallee` of
`declaration` for the module `[g]` whose body is `let y := g arguments; return x`, with arguments
that fit the parameters of `g` from the shapes `callerShapes` (`argumentsFit`). Then the lowered
function of `wrapper` refines its body in the model of the closed calls of `[g]`, from typed
arguments with the parameter shapes of `callerShapes`
(`ShapedModuleCallRefines`). -/
theorem ShapedCallRefines.wrapper
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {calleeShapes callerShapes : ShapeContext} {function : Clight.Function}
    {g declaration : Decl .impure} {code : Code .impure}
    (claim :
      ShapedCallRefines program runtime projectionIds primitives calleeShapes function g code)
    (value : g.value = .code code)
    {functions : Name → Option Clight.Function}
    (lookup : functions g.name = some function)
    (primitiveCalls : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → functions name = none)
    (wrapper :
      ModuleCallee program runtime projectionIds [g]
        (primitives.withPartialApply (GlobalInfo.ofDecls [g])) functions declaration)
    {decl : LetDecl .impure} {arguments : Array (Arg .impure)} {x : FVarId}
    (code_eq : wrapper.callee.code = .let decl (.return x))
    (call_eq : decl.value = .fap g.name arguments)
    (fit : argumentsFit callerShapes calleeShapes g.params.toList arguments.toList = true) :
    ShapedModuleCallRefines program runtime projectionIds primitives callerShapes [g]
      wrapper.callee.lowered.function declaration wrapper.callee.code := by
  intro values state entryState bodyState result typed shaped bound execution
  refine ClightCallRun.of_heapBelowNext fun below => ?_
  obtain ⟨callee, rfl, functionLookup, recursive⟩ := wrapper
  dsimp only at code_eq ⊢
  have invariant := HeapInvariant.bindParams_enter shaped below bound
  rw [code_eq] at execution
  have restricted := exec_shapedClosedCalls_of_wrapper call_eq fit invariant execution
  rw [← code_eq] at restricted
  have bound' :=
    (Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
      (primitives.closeCalls [g]).call _ _ _).symm.trans bound
  exact ClightCallRun.allArguments (bindParams_length_eq_of_some bound) callee.parameters_length
    (ClightCallRun.of_framedLocatedRecursive callee
      (fun entryLocals rootAllocation reserved rootMemory =>
        recursive _ (fun _ _ _ _ _ call => call.1) (claim.callsRefine value lookup primitiveCalls)
          entryLocals rootAllocation reserved rootMemory result bodyState)
      ((Source.bindParams_withCall
        (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls [g])))
        (shapedClosedCalls primitives calleeShapes g) _ _ _).trans bound')
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter _ _) bound)
      restricted)

/-- `ShapedCallRefines.wrapper` for a wrapper given as a `ReadyCallee` of the module `[g]`
(`ModuleCallee.ofReady`), over a checked program assembled from its certificate. The callee is
the only declaration of `[g]` with its name, so `ModuleCallee.ofReady` asks nothing of the
parameters of `g`. -/
theorem ShapedCallRefines.wrapper_of_readyCallee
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
      ShapedCallRefines program runtime projectionIds primitives calleeShapes function g code)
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
    ShapedModuleCallRefines program runtime projectionIds primitives callerShapes [g]
      ready.callee.lowered.function declaration ready.callee.code := by
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := ready
  exact claim.wrapper value lookup primitiveCalls
    (ModuleCallee.ofReady callee checkedProgramInput baseContext_eq functionLookup bodyReady
      fun ⟨_, caller, same⟩ ⟨_, member, named⟩ =>
        (named ((congrArg (·.name)
          ((List.mem_singleton.1 member).trans (List.mem_singleton.1 caller).symm)).trans
            same)).elim)
    code_eq call_eq fit

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext argumentsFit)

namespace Closing

namespace Input

/-- **The wrapper route (compiler IR → C refinement).** Let `input` be an input evaluated with the
inline-closure header (`inline`) whose body is `let y := g arguments; return x` for the
declaration `g` of the input `member` (`wrapper_eq`, `call_eq`), let the Clight function of
`member` refine its body over the program and runtime interface of that header from arguments
with the parameter shapes `calleeShapes` (`memberClaim`, as `shapedCallRefines_of_validateShaped`
gives), and let `ready` be a `ReadyCallee` of the declaration of `input` for the module
`[member.declaration]` at the function map `moduleFunctions [input, member]`, whose generated
callee has the body and the function of `input`. When neither declaration is named by an
modeled extern (`notExtern`), the function map takes the name of `g` to the function of
`member` (`lookup`), and the arguments fit the parameters of `g` from the shapes `callerShapes`
(`argumentsFit`), the Clight function of `input` refines its body in the model of the closed calls
of `[member.declaration]` (`ShapedModuleCallRefines`), from typed arguments with the parameter
shapes of `callerShapes`. -/
theorem wrapperCallRefines (input : Input) (inline : input.inlineClosure = true)
    (member : Input) {calleeShapes callerShapes : ShapeContext}
    (memberClaim :
      ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims calleeShapes
        member.function member.declaration member.code)
    (memberValue : member.declaration.value = .code member.code)
    (notExtern : ∀ other ∈ [input, member], other.declaration.name ∉ Source.primNames)
    (lookup : moduleFunctions [input, member] member.declaration.name = some member.function)
    (ready :
      ReadyCallee input.programCertificate (input.headerProgram inline)
        (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
        [member.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [member.declaration]))
        (moduleFunctions [input, member]) input.declaration)
    (function_eq : ready.callee.lowered.function = input.function)
    (code_eq : ready.callee.code = input.code)
    {decl : LetDecl .impure} {arguments : Array (Arg .impure)} {x : FVarId}
    (wrapper_eq : input.code = .let decl (.return x))
    (call_eq : decl.value = .fap member.declaration.name arguments)
    (fit :
      argumentsFit callerShapes calleeShapes member.declaration.params.toList
        arguments.toList = true) :
    ShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims callerShapes
      [member.declaration] input.function input.declaration input.code := by
  have claim := memberClaim.wrapper_of_readyCallee memberValue lookup
    (fun _ _ _ _ _ primitive =>
      moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames primitive))
    rfl ready (code_eq.trans wrapper_eq) call_eq fit
  rw [function_eq, code_eq] at claim
  exact claim

end Input

end Closing

end CertiLean.EndToEnd
