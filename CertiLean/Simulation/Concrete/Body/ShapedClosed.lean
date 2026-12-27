/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Shaped
public import CertiLean.Simulation.Concrete.Heap.Call.BelowNext

/-!
# Call-free bodies with object `cases`, in the model of their closed calls

`ShapedBodyReady.clightCallRun` proves the call of a generated function from its body certificate
(`ShapedBodyReady`) given a call relation `R` of the source model that the closed calls of the
module bound (`closed`) and whose typed calls refine the mapped Clight functions (`refined`,
`CallsRefine`). For a body certified with the empty call table (`functions := fun _ => none`),
`CallsRefine` holds for every relation: a call that maps no Clight function imposes nothing. So
the body's own closed-call model, `Runtime.model (primitives.closeCalls [declaration])`, closes
the claim with no call knot.

`ShapedCallRefines program runtime projectionIds primitives shapes function declaration code` is
the claim (compiler IR → C refinement, refinement): every run of `code` from the binding of typed arguments that have
the parameter shapes `shapes` claims, in the model of the
closed calls of `[declaration]` over `primitives`, gives a `ClightCallRun` of `function`. The
shape and frontier premises are those of `HeapInvariant.bindParams_enter`: the source `cases`
rule reads the header tag of any object (`Value.caseTag?`), so the tag the Clight
`lean_obj_tag` reads is the source's only on the states of the shape invariant.

`ShapedBodyReady.closedCallRun` is the run and `ShapedBodyReady.shapedCallRefines` the claim, for
every program, runtime, projection identifiers, primitives, shape context and generated callee.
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
`ShapedCallRefines program runtime projectionIds primitives shapes function declaration code`:
for every list of arguments `arguments` with the generated types of the parameters of
`declaration` and the parameter shapes `shapes` claims, in the heap of a source state `state`,
every binding `entryState` of the parameters to `arguments` in the
frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of `[declaration]` over `primitives`, give a
`ClightCallRun` of `function` from `state` to `Source.Model.leave state bodyState` with `result`,
which has the generated type of `declaration.type`.
-/
def ShapedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

namespace ShapedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : Runtime.Primitives} {shapes : ShapeContext}

/--
**The call of a generated function whose body is certified with the empty call table, in the
model of its closed calls (compiler IR → C refinement).** When the body of `callee` is certified for the module
`[callee.declaration]` over `primitives` with the partial applications at its arity and no mapped
callee (`ready`), the arguments `arguments` have the generated parameter types
(`typedArguments`) and the parameter shapes of `shapes` in the heap of `state` (`shaped`), and that
heap lies below its allocation frontier (`below`), every binding `entryState` of the parameters
and every run of the body from it to `result` in `bodyState`, in the model of
`primitives.closeCalls [callee.declaration]`, give a `ClightCallRun` of `callee.lowered.function`
from `state` to `Source.Model.leave state bodyState` with `result`.

This is `clightCallRun` with the call relation of the closed-call model: it is bounded by the
closed calls of the module because it is that relation, and its typed calls refine the empty
table because no name maps to a Clight function.
-/
theorem closedCallRun
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ShapedBodyReady certified program runtime projectionIds [callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) (fun _ => none)
        callee shapes callee.code)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (typedArguments : ParametersTyped callee.declaration.params.toList arguments)
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext)
    (bound :
      bindParams (Runtime.model (primitives.closeCalls [callee.declaration]))
        callee.declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model (primitives.closeCalls [callee.declaration])) JoinEnv.empty entryState
        callee.code (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  clightCallRun callee checkedProgramInput baseContext_eq ready
    (R := (primitives.closeCalls [callee.declaration]).call) (fun _ _ _ _ _ call => call)
    (fun _ _ _ _ _ _ _ mapped => by cases mapped) (fun _ _ _ _ _ _ _ mapped => by cases mapped)
    shaped below bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    execution

/--
**The claim of a call-free body with object `cases` (compiler IR → C refinement).** A body of the generated
function `callee` certified for the module `[callee.declaration]` with the empty call table
(`ready`) refines in the model of its closed calls: `ShapedCallRefines` of
`callee.lowered.function`, by `closedCallRun`.
-/
theorem shapedCallRefines
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ShapedBodyReady certified program runtime projectionIds [callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) (fun _ => none)
        callee shapes callee.code) :
    ShapedCallRefines program runtime projectionIds primitives shapes callee.lowered.function
      callee.declaration callee.code :=
  fun _ _ _ _ _ typedArguments shaped bound execution =>
    ClightCallRun.of_heapBelowNext fun below =>
    ready.closedCallRun callee checkedProgramInput baseContext_eq typedArguments shaped below bound
      execution

end ShapedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime
