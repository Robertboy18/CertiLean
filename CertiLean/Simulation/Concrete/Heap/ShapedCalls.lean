/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.ShapeJoins

/-!
# Calls of a checked body on shaped arguments

A body accepted by `codeShapeOk` makes every call on arguments that fit the parameter shapes of
the callee. This module states it as a run under a smaller call relation:

* `shapedCalls P signature calls`: the calls of `calls` on arguments with the parameter shapes of
  the called declarations (`ArgumentsShaped`), from a state whose objects lie below `next`;
* `HeapInvariant.execJoins_shapedCalls`: every run of a body accepted by `joinShapeOk`, under a
  join environment whose join points are checked (`FramesShaped`), from a state with the heap-shape
  invariant, with the concrete literal and boxing relations and shaped calls, is a run under
  `shapedCalls P signature` of its call relation, with the same result;
  `HeapInvariant.exec_shapedCalls` is its case at bodies without join points (`codeShapeOk`);
* `CallsRefineShapedWith run P signature functions calls`, `BodiesRefineShapedWith`: the call
  refinement of a module and the body refinement of its declarations on shaped arguments only;
  `CallsRefineWith.shaped` is the unconditional case;
* `BodiesRefineShapedWith.of_moduleJoins`: in a module whose bodies pass `joinShapeOk`
  (`ModuleJoinsShaped`), the body refinement on shaped arguments follows from body refinements on
  shaped entries that assume only the calls on shaped arguments; `BodiesRefineShapedWith.of_module`
  is its case at bodies without join points (`ModuleShaped`), `BodiesRefineShapedWith.of_bodies`
  its case at body refinements that assume nothing of their entries (`BodiesRefineWith`);
* `moduleCallRunWith_of_shapedClosedCall`, `callsRefineShapedWith_closeCalls`: the call knot on
  shaped arguments: if the primitive calls on shaped arguments refine and the bodies refine on
  shaped arguments, every closed call on shaped arguments refines.
-/

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- `shapedCalls P signature calls`: the calls of `calls` whose arguments have the parameter
shapes of every declaration of `P` with the called name (`ArgumentsShaped`), from a state whose
objects lie below `next`. -/
def shapedCalls (P : List (Decl .impure)) (signature : ShapeSignature)
    (calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop :=
  fun name arguments state state' result =>
    calls name arguments state state' result ∧
      ArgumentsShaped P signature name state.heap arguments ∧ state.HeapBelowNext

/-- A `let` value accepted by `letShapeOk`, evaluated from a state with the invariant, evaluates
the same way under `shapedCalls P signature` of the call relation: its call, if any, is on
arguments that fit the parameter shapes of the callee. -/
theorem evalLet_shapedCalls {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {state state' : (CertiLean.Runtime.model primitives).State} {type : Expr}
    {destination : FVarId} {letValue : LetValue .impure}
    {value : (CertiLean.Runtime.model primitives).Value}
    (ready : letShapeOk P signature shapes destination letValue = true)
    (invariant : HeapInvariant shapes state)
    (evaluation : EvalLet (CertiLean.Runtime.model primitives) state type letValue state' value) :
    EvalLet
      (Source.withCall (CertiLean.Runtime.model primitives)
        (shapedCalls P signature primitives.call))
      state type letValue state' value := by
  cases evaluation with
  | literal step => exact .literal step
  | erased => exact .erased
  | closureApply first second third =>
      exact .closureApply first (Source.evalArgs_withCall second) third
  | constructor arguments allocation =>
      exact .constructor (Source.evalArgs_withCall arguments) allocation
  | objectProjection first second => exact .objectProjection first second
  | usizeProjection first second => exact .usizeProjection first second
  | scalarProjection first second => exact .scalarProjection first second
  | fullApply evaluated called =>
      simp only [letShapeOk, Bool.and_eq_true] at ready
      exact .fullApply (Source.evalArgs_withCall evaluated)
        ⟨called, callArgumentsFit_sound invariant ready.1 evaluated, invariant.heapBelowNext⟩
  | partialApply first second =>
      exact .partialApply (Source.evalArgs_withCall first) second
  | reset first second => exact .reset first second
  | reuse first second third =>
      exact .reuse first (Source.evalArgs_withCall second) third
  | box first second => exact .box first second
  | unbox first second => exact .unbox first second
  | isShared first second => exact .isShared first second

/-- **A checked body with join points calls on shaped arguments.** Every run of a body accepted
by `joinShapeOk` under the join points `frames`, under a join environment `env` where the join
points of `frames` are checked (`FramesShaped`) with witnesses implied by `shapes` (`ShapesBelow`),
from a state with the invariant under `shapes`, with the concrete literal and boxing relations and
shaped calls (`calls`), is a run under `shapedCalls P signature primitives.call` with the same
result: each of its calls, in the body and in every join point it jumps to, is made on arguments
with the parameter shapes of the callee, from a state whose objects lie below `next`. -/
theorem HeapInvariant.execJoins_shapedCalls {P : List (Decl .impure)}
    {signature : ShapeSignature} {primitives : CertiLean.Runtime.Primitives}
    {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {env : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) env state code outcome) :
    ∀ {frames : List (FunDecl .impure × ShapeContext)} {shapes : ShapeContext},
      joinShapeOk P signature frames shapes result code = true →
      FramesShaped P signature result env frames →
      (∀ frame ∈ frames, ShapesBelow shapes frame.2) →
      HeapInvariant shapes state →
      Exec
        (Source.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call))
        env state code
        (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call) outcome) := by
  induction execution with
  | letStep evaluation _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk, Bool.and_eq_true] at ready
      obtain ⟨step, shaped⟩ := letStep_shaped literal boxing calls ready.1 invariant evaluation
      exact .letStep (evalLet_shapedCalls ready.1 invariant evaluation)
        (next ready.2 joined below ((invariant.step step).write shaped))
  | joinPoint _ next =>
      intro _ shapes ready joined below invariant
      obtain ⟨fresh, body, rest⟩ := joinShapeOk_jp ready
      refine .joinPoint (next rest ?_ ?_ invariant)
      · exact ⟨by simp [JoinEnv.insert], body, below, FramesShaped.insert fresh joined⟩
      · intro frame member
        rcases List.mem_cons.mp member with rfl | member
        · exact ShapesBelow.refl _
        · exact below frame member
  | jump found evaluation bound _ body =>
      intro _ _ ready joined below invariant
      obtain ⟨frame, rest, frameFound, fit, checked, restJoined, restBelow, frameBelow⟩ :=
        jumpShapeOk_sound ready joined below
      obtain rfl := Option.some.inj (found.symm.trans frameFound)
      obtain ⟨heapEq, nextEq, locals⟩ :=
        bindParams_shaped bound (argumentsFit_sound invariant fit evaluation)
          (fun localId _ read => frameBelow localId _ _ (invariant.localsShaped read))
      refine .jump found (Source.evalArgs_withCall evaluation)
        ((Source.bindParams_withCall _ _ _ _).trans bound)
        (body checked restJoined restBelow ⟨fun address object lookup => ?_, locals⟩)
      rw [heapEq] at lookup
      rw [nextEq]
      exact invariant.heapBelowNext address object lookup
  | cases discriminant tag selection _ body =>
      intro _ _ ready joined below invariant
      obtain ⟨alternative, member, rfl, selected⟩ :=
        invariant.selected discriminant tag selection
      obtain ⟨checked, narrowed⟩ := joinShapeOk_cases ready alternative member
      refine .cases discriminant tag selection ?_
      rcases narrowed with rfl | narrowed
      · exact body checked joined (fun _ member => nomatch member) selected
      · exact body checked joined (fun frame member => narrowed.trans (below frame member))
          selected
  | «return» read => intro _ _ _ _ _ _; exact .return read
  | unreachable => intro _ _ _ _ _ _; exact .unreachable
  | objectSet => intro _ _ ready; simp [joinShapeOk] at ready
  | usizeSet first second set _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk] at ready
      exact .usizeSet first second set
        (next ready joined below (invariant.step (ShapeStep.usizeSet set)))
  | scalarSet first second set _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk] at ready
      exact .scalarSet first second set
        (next ready joined below (invariant.step (ShapeStep.scalarSet set)))
  | setTag => intro _ _ ready; simp [joinShapeOk] at ready
  | increment first increment _ next =>
      intro _ _ ready joined below invariant
      simp only [joinShapeOk] at ready
      exact .increment first increment
        (next ready joined below (invariant.step (ShapeStep.increment increment)))
  | decrement => intro _ _ ready; simp [joinShapeOk] at ready
  | delete => intro _ _ ready; simp [joinShapeOk] at ready

/-- **A checked body calls on shaped arguments.** Every run of a body accepted by `codeShapeOk`
from a state with the invariant, with the concrete literal and boxing relations and shaped calls
(`calls`), is a run under `shapedCalls P signature primitives.call` with the same result: each of
its calls is made on arguments with the parameter shapes of the callee, from a state whose
objects lie below `next`. It is `HeapInvariant.execJoins_shapedCalls` with no join point in
scope. -/
theorem HeapInvariant.exec_shapedCalls {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives} {shapes : ShapeContext}
    {result : Option ObjectShape}
    (literal : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (calls : CallsShaped P signature primitives.call)
    {joins : JoinEnv} {state : (CertiLean.Runtime.model primitives).State}
    {code : Code .impure}
    {outcome : ExecResult (CertiLean.Runtime.model primitives)}
    (execution : Exec (CertiLean.Runtime.model primitives) joins state code outcome) :
    codeShapeOk P signature shapes result code = true → HeapInvariant shapes state →
      Exec
        (Source.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call))
        joins state code
        (Source.ExecResult.withCall (CertiLean.Runtime.model primitives)
          (shapedCalls P signature primitives.call) outcome) :=
  fun ready invariant =>
    HeapInvariant.execJoins_shapedCalls literal boxing calls execution
      (frames := []) (joinShapeOk_of_codeShapeOk code ready) trivial
      (fun _ member => nomatch member) invariant

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/-- Every typed call of `calls` for the module `P` on arguments with the parameter shapes of the
called declarations, from a state whose objects lie below `next` (`shapedCalls P signature calls`),
is a `ModuleCallRunWith run` for `functions`. -/
def CallsRefineShapedWith
    (run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop)
    (P : List (Decl .impure))
    (signature : ShapeSignature)
    (functions : Name → Option Clight.Function)
    (calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop) :
    Prop :=
  CallsRefineWith run P functions (shapedCalls P signature calls)

/-- A call relation whose typed calls refine (`CallsRefineWith`) refines on shaped arguments. -/
theorem CallsRefineWith.shaped
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {functions : Name → Option Clight.Function}
    {calls : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (refined : CallsRefineWith run P functions calls) :
    CallsRefineShapedWith run P signature functions calls :=
  fun name arguments state finalState result call =>
    refined name arguments state finalState result ⟨call.1, call.2.1⟩

/--
The body simulations of the declarations of `P` on shaped arguments: for every call relation `R`
contained in `Source.closedCall P primitives.call enter leave` whose calls on shaped arguments
refine (`CallsRefineShapedWith run P signature functions R`), every declaration `d` of `P` with
body `body` that `functions` maps to `function`, and every terminating run of `body` under `R`
from the caller state `state`, below its allocation frontier, with the parameters bound to
arguments of their types (`ParametersTyped`) and of the parameter shapes of `signature`
(`ParametersShaped`) in the frame `enter state`, `function` satisfies `run` from `state` to
`leave state bodyState` with the returned result, of the generated type of `d`'s result type.
-/
def BodiesRefineShapedWith
    (run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop)
    (P : List (Decl .impure))
    (signature : ShapeSignature)
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ R : Source.CallRel (Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result) →
    CallsRefineShapedWith run P signature functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
        state.HeapBelowNext →
        bindParams (Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        run d.name function (GeneratedValueType · d.type) arguments state
          (Source.Model.leave state bodyState) result

/-- A function map that maps no declaration of `P` has body refinements on shaped arguments:
`BodiesRefineShapedWith` asks nothing of a declaration that `functions` does not map. -/
theorem BodiesRefineShapedWith.of_eq_none
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (unmapped : ∀ d ∈ P, functions d.name = none) :
    BodiesRefineShapedWith run P signature primitives functions := by
  intro _ _ _ d member _ _ function mapped
  rw [unmapped d member] at mapped
  cases mapped

/--
**Bodies of a module with join points refine on shaped arguments.** Let the bodies of the module
`P` pass `joinShapeOk` under `signature` with no join point in scope (`module`), with the concrete
literal and boxing relations of `primitives` and shaped primitive calls (`primitiveCalls`). If, for
every call relation `R` contained in the closed calls of `P` whose typed calls refine at `run`,
every run of the body of a declaration of `P` from a binding of typed arguments with its parameter
shapes, in a heap below its allocation frontier, satisfies `run` (`bodies`), then the bodies refine
on shaped arguments (`BodiesRefineShapedWith`): a run under a relation whose calls refine only on
shaped arguments is a run under `shapedCalls P signature` of it
(`HeapInvariant.execJoins_shapedCalls`), whose calls refine.
-/
theorem BodiesRefineShapedWith.of_moduleJoins
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleJoinsShaped P signature)
    (bodies :
      ∀ R : Source.CallRel (Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CallsRefineWith run P functions R →
        ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
          ∀ arguments state entryState result bodyState,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams (Runtime.model primitives) d.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
                (.returned result bodyState) →
            run d.name function (GeneratedValueType · d.type) arguments state
              (Source.Model.leave state bodyState) result) :
    BodiesRefineShapedWith run P signature primitives functions := by
  intro R closed refined d member body value function mapped arguments state entryState result
    bodyState typed shaped below bound execution
  have callsShaped : CallsShaped P signature R :=
    CallsShaped.mono closed (closedCall_callsShapedJoins literal boxing primitiveCalls module)
  have restricted :=
    HeapInvariant.execJoins_shapedCalls (primitives := { primitives with call := R })
      (result := signature.result d.name) literal ⟨boxing.box, boxing.unbox⟩ callsShaped execution
      (frames := []) (module d member body value) trivial (fun _ member => nomatch member)
      (HeapInvariant.bindParams_enter shaped below bound)
  exact bodies (shapedCalls P signature R)
    (fun _ _ _ _ _ call => closed _ _ _ _ _ call.1) refined d member body value function mapped
    arguments state entryState result bodyState typed shaped below bound restricted

/--
**Bodies of a shaped module refine on shaped arguments.** Let the bodies of the module `P` pass
`codeShapeOk` under `signature` (`module`), with the concrete literal and boxing relations of
`primitives` and shaped primitive calls (`primitiveCalls`). If, for every call relation `R`
contained in the closed calls of `P` whose typed calls refine at `run`, every run of the body of a
declaration of `P` from a binding of typed arguments with its parameter shapes, in a heap below
its allocation frontier, satisfies `run` (`bodies`), then the bodies refine on shaped arguments
(`BodiesRefineShapedWith`): a run under a relation whose calls refine only on shaped arguments is
a run under `shapedCalls P signature` of it (`HeapInvariant.exec_shapedCalls`), whose calls
refine. It is `BodiesRefineShapedWith.of_moduleJoins` at `ModuleShaped.joins`.
-/
theorem BodiesRefineShapedWith.of_module
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (bodies :
      ∀ R : Source.CallRel (Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        CallsRefineWith run P functions R →
        ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
          ∀ arguments state entryState result bodyState,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams (Runtime.model primitives) d.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Source.withCall (Runtime.model primitives) R) .empty entryState body
                (.returned result bodyState) →
            run d.name function (GeneratedValueType · d.type) arguments state
              (Source.Model.leave state bodyState) result) :
    BodiesRefineShapedWith run P signature primitives functions :=
  BodiesRefineShapedWith.of_moduleJoins literal boxing primitiveCalls module.joins bodies

/-- **Bodies that refine refine on shaped arguments.** In a module whose bodies pass
`codeShapeOk` (`module`), with the concrete literal and boxing relations and shaped primitive
calls, body refinements that assume nothing of their entries (`BodiesRefineWith`, as the ready
callees of a module give them) refine on shaped arguments: `BodiesRefineShapedWith.of_module`
with the shape premises dropped. -/
theorem BodiesRefineShapedWith.of_bodies
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    {P : List (Decl .impure)} {signature : ShapeSignature} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (literal : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : Runtime.BoxingRefinement primitives)
    (primitiveCalls : CallsShaped P signature primitives.call)
    (module : ModuleShaped P signature)
    (bodies : BodiesRefineWith run P primitives functions) :
    BodiesRefineShapedWith run P signature primitives functions :=
  BodiesRefineShapedWith.of_module literal boxing primitiveCalls module
    fun R closed refined d member body value function mapped arguments state entryState result
      bodyState typed _ _ bound execution =>
    bodies R closed refined d member body value function mapped arguments state entryState result
      bodyState typed bound execution

/--
**The call knot on shaped arguments, at every run predicate.** Let `run` hold at every weaker
result predicate when it holds at one (`mono`). If the typed primitive calls on shaped arguments
refine at `run` (`CallsRefineShapedWith run P signature functions primitives.call`) and the bodies
of the declarations of `P` refine on shaped arguments (`BodiesRefineShapedWith`), every typed
closed call of `P` over `primitives.call` on arguments with the parameter shapes of the called
declarations, from a state below its allocation frontier, is a `ModuleCallRunWith run`.
-/
theorem moduleCallRunWith_of_shapedClosedCall
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    (mono :
      ∀ ⦃name function resultTyped weaker arguments state finalState result⦄,
        (resultTyped result → weaker result) →
          run name function resultTyped arguments state finalState result →
            run name function weaker arguments state finalState result)
    (primitiveRuns : CallsRefineShapedWith run P signature functions primitives.call)
    (bodies : BodiesRefineShapedWith run P signature primitives functions)
    {name : Name} {arguments : List Runtime.Value} {state finalState : Runtime.State}
    {result : Runtime.Value}
    (call :
      typedCalls P
        (shapedCalls P signature
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
        name arguments state finalState result) :
    ModuleCallRunWith run P functions name arguments state finalState result := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun (name : Name) (arguments : List Runtime.Value) (state finalState : Runtime.State)
        (result : Runtime.Value) =>
      ModuleArgumentsTyped P name arguments →
        ArgumentsShaped P signature name state.heap arguments → state.HeapBelowNext →
          ModuleCallRunWith run P functions name arguments state finalState result)
    ?_ ?_ call.2.1 call.1 call.2.2.1 call.2.2.2
  · intro name arguments state finalState result primitive typed shaped below
    exact primitiveRuns name arguments state finalState result ⟨typed, primitive, shaped, below⟩
  · intro R closed refined d member body value arguments state entryState result bodyState
      bound execution typed shaped below function mapped
    exact ⟨fun _ => rfl,
      mono (fun resultTyped _ => ⟨d, member, rfl, resultTyped⟩)
        (bodies R closed
          (fun _ _ _ _ _ call => refined _ _ _ _ _ call.2.1 call.1 call.2.2.1 call.2.2.2) d
          member body value function mapped arguments state entryState result bodyState
          (typed d member rfl) (shaped d member rfl) below bound execution)⟩

/-- **The call knot on shaped arguments.** Under the hypotheses of
`moduleCallRunWith_of_shapedClosedCall` for the primitives with the partial applications at the
arities of `P`, the calls of the model of `closeCalls P primitives` on shaped arguments refine
at `run`. -/
theorem callsRefineShapedWith_closeCalls
    {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {run :
      Name → Clight.Function → (Runtime.Value → Prop) → List Runtime.Value → Runtime.State →
        Runtime.State → Runtime.Value → Prop}
    (mono :
      ∀ ⦃name function resultTyped weaker arguments state finalState result⦄,
        (resultTyped result → weaker result) →
          run name function resultTyped arguments state finalState result →
            run name function weaker arguments state finalState result)
    (primitiveRuns : CallsRefineShapedWith run P signature functions primitives.call)
    (bodies :
      BodiesRefineShapedWith run P signature (primitives.withPartialApply (GlobalInfo.ofDecls P))
        functions) :
    CallsRefineShapedWith run P signature functions (primitives.closeCalls P).call :=
  fun _ _ _ _ _ call =>
    moduleCallRunWith_of_shapedClosedCall
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) mono primitiveRuns bodies
      call

end CertiLean.CompCert.V318.Concrete.Runtime
