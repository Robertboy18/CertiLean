/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Closed

/-!
# Monotonicity of closed calls in the effect relations of the runtime model

`exec_mono` widens the call relation of a runtime model. This module widens five more relations:
literals, partial applications, `isShared`, decrements and deletions (`Effects`).

* `Effects`, `RuntimeModel.effects`, `RuntimeModel.withEffects`: the five relations of a model
  and the model with them replaced, which has the values, states and other relations of `rt`;
* `Effects.Le`: each relation of one set of effects is contained in the same relation of
  another;
* `exec_mono_effects`: `Exec` is monotone in the effects;
* `closedCall_mono_effects`: `closedCall` is monotone in the effects: every closed call of a
  module over `rt` is a closed call over `rt.withEffects effects` for wider `effects`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source

/-- The relations of a runtime model with values `Value` and states `State` for literals, partial
applications, `isShared`, decrements and deletions. -/
structure Effects (Value State : Type) where
  /-- The relation of literals. -/
  literal : LitValue → State → State → Value → Prop
  /-- The relation of partial applications. -/
  partialApply : Name → List Value → State → State → Value → Prop
  /-- The relation of `isShared`. -/
  isShared : Value → State → State → Value → Prop
  /-- The relation of decrements. -/
  decrement : Value → Nat → Bool → Bool → Option Nat → State → State → Prop
  /-- The relation of deletions. -/
  delete : Value → State → State → Prop

/-- Each relation of `effects` is contained in the same relation of `effects'`. -/
structure Effects.Le {Value State : Type} (effects effects' : Effects Value State) : Prop where
  /-- Literals. -/
  literal : ∀ literal state state' value,
    effects.literal literal state state' value → effects'.literal literal state state' value
  /-- Partial applications. -/
  partialApply : ∀ name values state state' result,
    effects.partialApply name values state state' result →
      effects'.partialApply name values state state' result
  /-- `isShared`. -/
  isShared : ∀ value state state' result,
    effects.isShared value state state' result → effects'.isShared value state state' result
  /-- Decrements. -/
  decrement : ∀ value count check persistent objects state state',
    effects.decrement value count check persistent objects state state' →
      effects'.decrement value count check persistent objects state state'
  /-- Deletions. -/
  delete : ∀ value state state', effects.delete value state state' →
    effects'.delete value state state'

/-- The effects of the runtime model `rt`. -/
def _root_.CertiLean.RuntimeModel.effects (rt : RuntimeModel) :
    Source.Effects rt.Value rt.State where
  literal := rt.literal
  partialApply := rt.partialApply
  isShared := rt.isShared
  decrement := rt.decrement
  delete := rt.delete

/-- The model `rt` with its effects replaced by `effects`. -/
def _root_.CertiLean.RuntimeModel.withEffects (rt : RuntimeModel)
    (effects : Source.Effects rt.Value rt.State) :
    RuntimeModel :=
  { rt with
    literal := effects.literal
    partialApply := effects.partialApply
    isShared := effects.isShared
    decrement := effects.decrement
    delete := effects.delete }

variable {rt : RuntimeModel} {effects : Effects rt.Value rt.State}

/-- An `ExecResult` of `rt`, read in `rt.withEffects effects` (the two models share values and
states). -/
def ExecResult.withEffects (rt : RuntimeModel) (effects : Effects rt.Value rt.State) :
    ExecResult rt → ExecResult (rt.withEffects effects)
  | .returned v s => .returned v s
  | .unreachable s => .unreachable s

/-- Argument evaluation does not depend on the effects. -/
theorem evalArg_withEffects {s : rt.State} {a : Arg .impure} {v : rt.Value} :
    EvalArg rt s a v → EvalArg (rt.withEffects effects) s a v
  | .erased => .erased
  | .fvar h => .fvar h

/-- Argument-list evaluation does not depend on the effects. -/
theorem evalArgs_withEffects {s : rt.State} {as : List (Arg .impure)} {vs : List rt.Value} :
    EvalArgs rt s as vs → EvalArgs (rt.withEffects effects) s as vs
  | .nil => .nil
  | .cons h t => .cons (evalArg_withEffects h) (evalArgs_withEffects t)

/-- Let-value evaluation is monotone in the effects. -/
theorem evalLet_mono_effects (le : rt.effects.Le effects) {s s' : rt.State} {ty : Expr}
    {lv : LetValue .impure} {v : rt.Value} :
    EvalLet rt s ty lv s' v → EvalLet (rt.withEffects effects) s ty lv s' v
  | .literal h => .literal (le.literal _ _ _ _ h)
  | .erased => .erased
  | .closureApply h1 h2 h3 => .closureApply h1 (evalArgs_withEffects h2) h3
  | .constructor h1 h2 => .constructor (evalArgs_withEffects h1) h2
  | .objectProjection h1 h2 => .objectProjection h1 h2
  | .usizeProjection h1 h2 => .usizeProjection h1 h2
  | .scalarProjection h1 h2 => .scalarProjection h1 h2
  | .fullApply h1 h2 => .fullApply (evalArgs_withEffects h1) h2
  | .partialApply h1 h2 => .partialApply (evalArgs_withEffects h1) (le.partialApply _ _ _ _ _ h2)
  | .reset h1 h2 => .reset h1 h2
  | .reuse h1 h2 h3 => .reuse h1 (evalArgs_withEffects h2) h3
  | .box h1 h2 => .box h1 h2
  | .unbox h1 h2 => .unbox h1 h2
  | .isShared h1 h2 => .isShared h1 (le.isShared _ _ _ _ h2)

/-- Parameter binding does not depend on the effects. -/
theorem bindParams_withEffects (effects : Effects rt.Value rt.State) :
    ∀ (ps : List (Param .impure)) (vs : List rt.Value) (s : rt.State),
      bindParams (rt.withEffects effects) ps vs s = bindParams rt ps vs s
  | [], [], _ => rfl
  | _ :: ps, _ :: vs, _ => bindParams_withEffects effects ps vs _
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

/-- `Exec` is monotone in the effects: a run in `rt` is a run in `rt.withEffects effects` when
each effect relation of `rt` is contained in that of `effects`. -/
theorem exec_mono_effects (le : rt.effects.Le effects) {J : JoinEnv} {s : rt.State}
    {code : Code .impure} {res : ExecResult rt} (h : Exec rt J s code res) :
    Exec (rt.withEffects effects) J s code (ExecResult.withEffects rt effects res) := by
  induction h with
  | letStep hv _ ih => exact .letStep (evalLet_mono_effects le hv) ih
  | joinPoint _ ih => exact .joinPoint ih
  | jump hj ha hb _ ih =>
      exact .jump hj (evalArgs_withEffects ha) ((bindParams_withEffects _ _ _ _).trans hb) ih
  | cases hd ht hs _ ih => exact .cases hd ht hs ih
  | «return» hv => exact .return hv
  | unreachable => exact .unreachable
  | objectSet h1 h2 h3 _ ih => exact .objectSet h1 (evalArg_withEffects h2) h3 ih
  | usizeSet h1 h2 h3 _ ih => exact .usizeSet h1 h2 h3 ih
  | scalarSet h1 h2 h3 _ ih => exact .scalarSet h1 h2 h3 ih
  | setTag h1 h2 _ ih => exact .setTag h1 h2 ih
  | increment h1 h2 _ ih => exact .increment h1 h2 ih
  | decrement h1 h2 _ ih => exact .decrement h1 (le.decrement _ _ _ _ _ _ _ h2) ih
  | delete h1 h2 _ ih => exact .delete h1 (le.delete _ _ _ h2) ih

/-- **`closedCall` is monotone in the effects.** When each of the literal, partial application,
`isShared`, decrement and deletion relations of `rt` is contained in that of `effects`, every
closed call of the module `P` over `rt` (with the primitive relation `prim`, the frames `enter`
and the returns `leave`) is a closed call of `P` over `rt.withEffects effects`. -/
theorem closedCall_mono_effects (le : rt.effects.Le effects) {P : List (Decl .impure)}
    {prim : CallRel rt} {enter : rt.State → rt.State} {leave : rt.State → rt.State → rt.State}
    {f : Name} {vs : List rt.Value} {s s' : rt.State} {r : rt.Value}
    (h : closedCall P prim enter leave f vs s s' r) :
    closedCall (rt := rt.withEffects effects) P prim enter leave f vs s s' r := by
  refine closedCall_induction (rt := rt)
    (T := closedCall (rt := rt.withEffects effects) P prim enter leave)
    (fun _ _ _ _ _ hp => closedCall_prim hp) ?_ h
  intro R _ hT d hd body hval vs s s₀ r s₁ hb he
  have hwide : Exec ((withCall rt R).withEffects effects) .empty s₀ body
      (ExecResult.withEffects (withCall rt R) effects (.returned r s₁)) :=
    exec_mono_effects (rt := withCall rt R) le he
  exact closedCall_body hd hval ((bindParams_withEffects effects _ _ _).trans hb)
    (exec_mono (rt := (withCall rt R).withEffects effects) hT hwide)

end CertiLean.Source
