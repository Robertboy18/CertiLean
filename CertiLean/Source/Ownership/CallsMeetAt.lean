/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Enter

/-!
# Runs whose calls meet a condition, through join points

`CallsMeet` (module `Enter`) covers code without join points. The reset blocks of the compiler
run their calls inside join points (`jp resetjp …`, entered by a `jmp`), so a condition on the
calls of such a body must follow the jumps.

* `CallsMeetAt rt S joins state code`: every run of `code` from `state` in `rt` under the join
  points `joins` applies (`fap`) a function `f` at values `vs` in a state `s` only where `S f vs s`.
  Each step quantifies over every transition of `rt` from the current state, a `jp` adds its join
  point and a `jmp` continues at the body of its join point in `joins` from every state that binds
  its parameters. As an inductive predicate it holds of code whose join points are entered finitely
  often, which is the case of every code without a join point that jumps to itself.
* `CallsMeetAt.mono`: code that meets a condition meets every weaker one.
* `exec_restrictCallsAt`: a run of such code is a run under the calls restricted to `S`.

It holds for every runtime model, condition, join environment, state and code.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source.Ownership.Invariant

/-- `CallsMeetAt rt S joins state code`: every run of `code` from `state` in `rt` under the join
points `joins` applies (`fap`) a function `f` at values `vs` in a state `s` only where `S f vs s`.
Each step quantifies over every transition of `rt` from the current state; a `jp` adds its join
point to `joins`, and a `jmp` continues at the body of its join point in `joins` from every state
that binds the parameters to the values of the arguments. -/
inductive CallsMeetAt (rt : RuntimeModel) (S : Name → List rt.Value → rt.State → Prop) :
    JoinEnv → rt.State → Code .impure → Prop where
  /-- A `let`: its full application meets `S`, and the code after it meets `CallsMeetAt` after
  every evaluation of its value. -/
  | «let» {joins : JoinEnv} {state : rt.State} {decl : LetDecl .impure} {next : Code .impure}
      (calls : ∀ f args, decl.value = .fap f args → ∀ values,
        EvalArgs rt state args.toList values → S f values state)
      (rest : ∀ state' value, EvalLet rt state decl.type decl.value state' value →
        CallsMeetAt rt S joins (rt.write state' decl.fvarId value) next) :
      CallsMeetAt rt S joins state (.let decl next)
  /-- A join point: the code after it meets `CallsMeetAt` with the join point added. -/
  | joinPoint {joins : JoinEnv} {state : rt.State} {decl : FunDecl .impure}
      {next : Code .impure}
      (rest : CallsMeetAt rt S (joins.insert decl) state next) :
      CallsMeetAt rt S joins state (.jp decl next)
  /-- A jump: the body of its join point meets `CallsMeetAt` from every state that binds the
  parameters to the values of the arguments. -/
  | jump {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} {args : Array (Arg .impure)}
      (body : ∀ decl values state', joins fvarId = some decl →
        EvalArgs rt state args.toList values →
        bindParams rt decl.params.toList values state = some state' →
        CallsMeetAt rt S joins state' decl.value) :
      CallsMeetAt rt S joins state (.jmp fvarId args)
  /-- A `cases`: every alternative meets `CallsMeetAt`. -/
  | cases {joins : JoinEnv} {state : rt.State} {cases : Cases .impure}
      (alternatives : ∀ alt ∈ cases.alts.toList, CallsMeetAt rt S joins state alt.getCode) :
      CallsMeetAt rt S joins state (.cases cases)
  /-- A `return`. -/
  | «return» {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} :
      CallsMeetAt rt S joins state (.return fvarId)
  /-- An `unreachable`. -/
  | unreach {joins : JoinEnv} {state : rt.State} {type : Expr} :
      CallsMeetAt rt S joins state (.unreach type)
  /-- An object store: the code after it meets `CallsMeetAt` after every store. -/
  | objectSet {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} {index : Nat}
      {arg : Arg .impure} {next : Code .impure}
      (rest : ∀ object value state', rt.read state fvarId = some object →
        EvalArg rt state arg value → rt.objectSet object index value state state' →
        CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.oset fvarId index arg next)
  /-- A word store. -/
  | usizeSet {joins : JoinEnv} {state : rt.State} {fvarId valueId : FVarId} {index : Nat}
      {next : Code .impure}
      (rest : ∀ object value state', rt.read state fvarId = some object →
        rt.read state valueId = some value → rt.usizeSet object index value state state' →
        CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.uset fvarId index valueId next)
  /-- A scalar store. -/
  | scalarSet {joins : JoinEnv} {state : rt.State} {fvarId valueId : FVarId}
      {index offset : Nat} {type : Expr} {next : Code .impure}
      (rest : ∀ object value state', rt.read state fvarId = some object →
        rt.read state valueId = some value →
        rt.scalarSet object index offset value type state state' →
        CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.sset fvarId index offset valueId type next)
  /-- A tag store. -/
  | setTag {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} {tag : Nat}
      {next : Code .impure}
      (rest : ∀ object state', rt.read state fvarId = some object →
        rt.setTag object tag state state' → CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.setTag fvarId tag next)
  /-- An increment. -/
  | increment {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} {count : Nat}
      {check persistent : Bool} {next : Code .impure}
      (rest : ∀ value state', rt.read state fvarId = some value →
        rt.increment value count check persistent state state' →
        CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.inc fvarId count check persistent next)
  /-- A decrement. -/
  | decrement {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} {count : Nat}
      {check persistent : Bool} {objects : Option Nat} {next : Code .impure}
      (rest : ∀ value state', rt.read state fvarId = some value →
        rt.decrement value count check persistent objects state state' →
        CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.dec fvarId count check persistent objects next)
  /-- A deletion. -/
  | delete {joins : JoinEnv} {state : rt.State} {fvarId : FVarId} {next : Code .impure}
      (rest : ∀ value state', rt.read state fvarId = some value →
        rt.delete value state state' → CallsMeetAt rt S joins state' next) :
      CallsMeetAt rt S joins state (.del fvarId next)

/-- **A weaker condition is met**: code that meets `CallsMeetAt rt S` meets `CallsMeetAt rt S'`
for every condition `S'` that holds wherever `S` does. For every runtime model, join
environment, state and code. -/
theorem CallsMeetAt.mono {rt : RuntimeModel} {S S' : Name → List rt.Value → rt.State → Prop}
    (weaker : ∀ f vs s, S f vs s → S' f vs s) {joins : JoinEnv} {state : rt.State}
    {code : Code .impure} (calls : CallsMeetAt rt S joins state code) :
    CallsMeetAt rt S' joins state code := by
  induction calls with
  | «let» calls _ ih =>
      exact .let (fun f args value_eq values arguments =>
        weaker _ _ _ (calls f args value_eq values arguments)) ih
  | joinPoint _ ih => exact .joinPoint ih
  | jump _ ih => exact .jump ih
  | cases _ ih => exact .cases ih
  | «return» => exact .return
  | unreach => exact .unreach
  | objectSet _ ih => exact .objectSet ih
  | usizeSet _ ih => exact .usizeSet ih
  | scalarSet _ ih => exact .scalarSet ih
  | setTag _ ih => exact .setTag ih
  | increment _ ih => exact .increment ih
  | decrement _ ih => exact .decrement ih
  | delete _ ih => exact .delete ih

/-- **A run whose calls meet a condition, through join points, is a run under the restricted
calls**: a run under `rt` of a code that meets `CallsMeetAt rt S joins state` is a run under the
calls of `rt` restricted to `S` at the values and the caller state. For every runtime model,
condition, join environment, state and code. -/
theorem exec_restrictCallsAt {rt : RuntimeModel} {S : Name → List rt.Value → rt.State → Prop}
    {joins : JoinEnv} {state : rt.State} {code : Code .impure} {result : ExecResult rt}
    (run : Exec rt joins state code result) (calls : CallsMeetAt rt S joins state code) :
    Exec (Source.withCall rt fun f vs s s' v => rt.call f vs s s' v ∧ S f vs s) joins state code
      (Source.ExecResult.withCall rt _ result) := by
  induction run with
  | letStep value _ ih =>
      cases calls with
      | «let» calls rest =>
          exact .letStep (evalLet_restrict (fun f args value_eq values arguments call =>
            ⟨call, calls f args value_eq values arguments⟩) value) (ih (rest _ _ value))
  | joinPoint _ ih =>
      cases calls with
      | joinPoint rest => exact .joinPoint (ih rest)
  | jump join arguments binding _ ih =>
      cases calls with
      | jump body =>
          exact .jump join (Source.evalArgs_withCall arguments)
            ((Source.bindParams_withCall _ _ _ _).trans binding)
            (ih (body _ _ _ join arguments binding))
  | cases discriminant tag selection _ ih =>
      cases calls with
      | cases alternatives =>
          obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selection
          exact .cases discriminant tag selection (ih (alternatives alt member))
  | «return» value => exact .return value
  | unreachable => exact .unreachable
  | objectSet object value set _ ih =>
      cases calls with
      | objectSet rest =>
          exact .objectSet object (Source.evalArg_withCall value) set
            (ih (rest _ _ _ object value set))
  | usizeSet object value set _ ih =>
      cases calls with
      | usizeSet rest => exact .usizeSet object value set (ih (rest _ _ _ object value set))
  | scalarSet object value set _ ih =>
      cases calls with
      | scalarSet rest => exact .scalarSet object value set (ih (rest _ _ _ object value set))
  | setTag object set _ ih =>
      cases calls with
      | setTag rest => exact .setTag object set (ih (rest _ _ object set))
  | increment value step _ ih =>
      cases calls with
      | increment rest => exact .increment value step (ih (rest _ _ value step))
  | decrement value step _ ih =>
      cases calls with
      | decrement rest => exact .decrement value step (ih (rest _ _ value step))
  | delete value step _ ih =>
      cases calls with
      | delete rest => exact .delete value step (ih (rest _ _ value step))

end CertiLean.Source.Ownership.Invariant
