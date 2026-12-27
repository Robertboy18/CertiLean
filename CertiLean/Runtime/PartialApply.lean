/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closure
public import CertiLean.Runtime.Model

/-!
# The concrete partial application

`closurePartialApply globals` is the `partialApply` primitive of the concrete heap model: `pap f
args` allocates `HeapObject.initialClosure f n args` (`PartialApplication`), where `n` is the
readiness arity `globals.functionArity f`, the arity the emitter passes to `lean_alloc_closure`
(`info.signature.params.size`, in `Direct.emitPartialApplication`, equal to `n` under
`ContextCoversGlobals`), and `args` has fewer than `n` entries (the assertion `num_fixed < arity`
of `lean_alloc_closure`, `lean.h:987`, and the readiness condition of `pap`).

* `closurePartialApply`, `Primitives.withPartialApply`: the primitive and primitives using it;
* `closurePartialApply_iff`: it is the allocation `State.allocateClosure`;
* `closurePartialApply_of_ready`: a ready `pap` with object arguments has one;
* `EvalLet.partialApply_iff`, `Runtime.evalLet_pap_of_ready`: the `pap` rule inverted in every
  runtime model, and run in `model (primitives.withPartialApply globals)`;
* `GlobalInfo.ofDecls`: the arities of the declarations of a module, the arities of the closed
  model `Runtime.Primitives.closeCalls`;
* `RuntimeModel.withPartialApply`, `exec_withPartialApply`: a model with its partial applications
  replaced, and the monotonicity of `Exec` in them.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/--
The concrete partial application at the readiness arities of `globals`: `function` has arity
`n = globals.functionArity function`, the fixed arguments are fewer than `n`, and the result is
the closure `HeapObject.initialClosure function n fixedArgs` allocated at `state.next`.
-/
def closurePartialApply (globals : GlobalInfo) (function : Name) (fixedArgs : List Value)
    (state state' : State) (result : Value) : Prop :=
  ∃ n, globals.functionArity function = some n ∧ fixedArgs.length < n ∧
    PartialApplication function n fixedArgs state state' result

/-- `primitives` with `partialApply` replaced by `closurePartialApply globals`. -/
def Primitives.withPartialApply (primitives : Primitives) (globals : GlobalInfo) : Primitives :=
  { primitives with partialApply := closurePartialApply globals }

/-- A concrete partial application is the allocation of its closure. -/
theorem closurePartialApply_iff {globals : GlobalInfo} {function : Name}
    {fixedArgs : List Value} {state state' : State} {result : Value} :
    closurePartialApply globals function fixedArgs state state' result ↔
      ∃ n, globals.functionArity function = some n ∧ fixedArgs.length < n ∧
        allObjectValues fixedArgs ∧
        state' = (state.allocateClosure function n fixedArgs).1 ∧ result = .heap state.next := by
  constructor
  · rintro ⟨n, harity, hlength, application⟩
    exact ⟨n, harity, hlength, application.argumentsObjectValues, application.state_eq,
      application.result_eq⟩
  · rintro ⟨n, harity, hlength, hobjects, rfl, rfl⟩
    exact ⟨n, harity, hlength, ⟨rfl, hobjects⟩⟩

/--
A ready `pap function args` whose `args.size` fixed arguments are object values has a concrete
partial application: the closure of `function` at its readiness arity, allocated at
`state.next`.
-/
theorem closurePartialApply_of_ready {globals : GlobalInfo} {limits : RuntimeLimits}
    {scope : Scope} {resultType : Expr} {function : Name} {args : Array (Arg .impure)}
    (ready : LetReady globals limits scope resultType (.pap function args))
    {fixedArgs : List Value} (length_eq : fixedArgs.length = args.size)
    (objects : allObjectValues fixedArgs) (state : State) :
    ∃ n, globals.functionArity function = some n ∧
      closurePartialApply globals function fixedArgs state
        (state.allocateClosure function n fixedArgs).1 (.heap state.next) := by
  obtain ⟨n, harity, hlength⟩ := ready.partial_application_arity
  exact ⟨n, harity, closurePartialApply_iff.mpr
    ⟨n, harity, length_eq ▸ hlength, objects, rfl, rfl⟩⟩

end CertiLean.Runtime

namespace CertiLean

open Lean Lean.Compiler.LCNF

/-- A `pap` evaluates exactly when its arguments evaluate and `partialApply` relates them. -/
theorem EvalLet.partialApply_iff
    (rt : RuntimeModel) (state state' : rt.State)
    (resultType : Expr) (functionName : Name)
    (args : Array (Arg .impure)) (result : rt.Value) :
    EvalLet rt state resultType (.pap functionName args) state' result ↔
      ∃ values,
        EvalArgs rt state args.toList values ∧
          rt.partialApply functionName values state state' result := by
  constructor
  · intro evaluation
    cases evaluation with
    | partialApply arguments application =>
        exact ⟨_, arguments, application⟩
  · rintro ⟨values, arguments, application⟩
    exact .partialApply arguments application

/--
In the concrete heap model with the concrete partial application, a ready `pap` whose arguments
evaluate to object values evaluates: to the closure of `functionName` at its readiness arity,
allocated at `state.next`.
-/
theorem Runtime.evalLet_pap_of_ready
    {primitives : Runtime.Primitives} {globals : GlobalInfo} {limits : RuntimeLimits}
    {scope : Scope} {state : Runtime.State} {resultType : Expr} {functionName : Name}
    {args : Array (Arg .impure)} {values : List Runtime.Value}
    (ready : LetReady globals limits scope resultType (.pap functionName args))
    (arguments :
      EvalArgs (Runtime.model (primitives.withPartialApply globals)) state args.toList values)
    (objects : Runtime.allObjectValues values) :
    ∃ n, globals.functionArity functionName = some n ∧
      EvalLet (Runtime.model (primitives.withPartialApply globals)) state resultType
        (.pap functionName args) (state.allocateClosure functionName n values).1
        (.heap state.next) := by
  obtain ⟨n, harity, application⟩ :=
    Runtime.closurePartialApply_of_ready ready
      (by rw [← Array.length_toList]; exact arguments.length_eq) objects state
  exact ⟨n, harity, .partialApply arguments application⟩

end CertiLean

namespace CertiLean

open Lean Lean.Compiler.LCNF

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

/--
The arities of the declarations of the module `P`: the arity of `function` is the number of
parameters of the first declaration of `P` named `function`, and no name has constructor tags.
`Runtime.Primitives.closeCalls P` answers the partial applications of its closed model with
`Runtime.closurePartialApply (GlobalInfo.ofDecls P)`. The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`).
-/
def GlobalInfo.ofDecls (P : List (Decl .impure)) : GlobalInfo where
  functionArity function := (P.find? (·.name == function)).map (·.params.size)
  constructorTags _ := []

end ByteComparisons

/-- The model `rt` with its partial applications answered by `partialApply`. -/
def RuntimeModel.withPartialApply (rt : RuntimeModel)
    (partialApply : Name → List rt.Value → rt.State → rt.State → rt.Value → Prop) :
    RuntimeModel :=
  { rt with partialApply := partialApply }

variable {rt : RuntimeModel}
  {partialApply : Name → List rt.Value → rt.State → rt.State → rt.Value → Prop}

/-- An `ExecResult` of `rt`, read in `rt.withPartialApply partialApply` (the two models share
values and states). -/
def ExecResult.withPartialApply (rt : RuntimeModel)
    (partialApply : Name → List rt.Value → rt.State → rt.State → rt.Value → Prop) :
    ExecResult rt → ExecResult (rt.withPartialApply partialApply)
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- Argument evaluation does not depend on the partial applications. -/
theorem evalArg_withPartialApply {s : rt.State} {a : Arg .impure} {v : rt.Value} :
    EvalArg rt s a v → EvalArg (rt.withPartialApply partialApply) s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- Argument-list evaluation does not depend on the partial applications. -/
theorem evalArgs_withPartialApply {s : rt.State} {as : List (Arg .impure)}
    {vs : List rt.Value} :
    EvalArgs rt s as vs → EvalArgs (rt.withPartialApply partialApply) s as vs
  | .nil => .nil
  | .cons h t => .cons (evalArg_withPartialApply h) (evalArgs_withPartialApply t)

/-- Parameter binding does not depend on the partial applications. -/
theorem bindParams_withPartialApply :
    ∀ (ps : List (Param .impure)) (vs : List rt.Value) (s : rt.State),
      bindParams (rt.withPartialApply partialApply) ps vs s = bindParams rt ps vs s
  | [], [], _ => rfl
  | _ :: ps, _ :: vs, _ => bindParams_withPartialApply ps vs _
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-- Let-value evaluation is monotone in the partial applications. -/
theorem evalLet_withPartialApply
    (contained : ∀ f vs s s' v, rt.partialApply f vs s s' v → partialApply f vs s s' v)
    {s s' : rt.State} {ty : Expr} {lv : LetValue .impure} {v : rt.Value} :
    EvalLet rt s ty lv s' v → EvalLet (rt.withPartialApply partialApply) s ty lv s' v
  | .literal h => .literal h
  | .erased => .erased
  | .closureApply h1 h2 h3 => .closureApply h1 (evalArgs_withPartialApply h2) h3
  | .constructor h1 h2 => .constructor (evalArgs_withPartialApply h1) h2
  | .objectProjection h1 h2 => .objectProjection h1 h2
  | .usizeProjection h1 h2 => .usizeProjection h1 h2
  | .scalarProjection h1 h2 => .scalarProjection h1 h2
  | .fullApply h1 h2 => .fullApply (evalArgs_withPartialApply h1) h2
  | .partialApply h1 h2 =>
      .partialApply (evalArgs_withPartialApply h1) (contained _ _ _ _ _ h2)
  | .reset h1 h2 => .reset h1 h2
  | .reuse h1 h2 h3 => .reuse h1 (evalArgs_withPartialApply h2) h3
  | .box h1 h2 => .box h1 h2
  | .unbox h1 h2 => .unbox h1 h2
  | .isShared h1 h2 => .isShared h1 h2

/-- `Exec` is monotone in the partial applications: a run of `rt` is a run of
`rt.withPartialApply partialApply` with the same result whenever `partialApply` contains the
partial applications of `rt`. -/
theorem exec_withPartialApply
    (contained : ∀ f vs s s' v, rt.partialApply f vs s s' v → partialApply f vs s s' v)
    {J : JoinEnv} {s : rt.State} {code : Code .impure} {res : ExecResult rt}
    (h : Exec rt J s code res) :
    Exec (rt.withPartialApply partialApply) J s code
      (ExecResult.withPartialApply rt partialApply res) := by
  induction h with
  | letStep hv _ ih => exact .letStep (evalLet_withPartialApply contained hv) ih
  | joinPoint _ ih => exact .joinPoint ih
  | jump hj ha hb _ ih =>
      exact .jump hj (evalArgs_withPartialApply ha)
        ((bindParams_withPartialApply _ _ _).trans hb) ih
  | cases hd ht hs _ ih => exact .cases hd ht hs ih
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih => exact .objectSet h1 (evalArg_withPartialApply h2) h3 ih
  | usizeSet h1 h2 h3 _ ih => exact .usizeSet h1 h2 h3 ih
  | scalarSet h1 h2 h3 _ ih => exact .scalarSet h1 h2 h3 ih
  | setTag h1 h2 _ ih => exact .setTag h1 h2 ih
  | increment h1 h2 _ ih => exact .increment h1 h2 ih
  | decrement h1 h2 _ ih => exact .decrement h1 h2 ih
  | delete h1 h2 _ ih => exact .delete h1 h2 ih

end CertiLean
