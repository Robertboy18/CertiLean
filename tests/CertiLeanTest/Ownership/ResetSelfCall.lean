/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.TreeSize
import CertiLean.Simulation.Concrete.Heap.Covered.RunBound
import CertiLean.Source.Ownership.CallsMeetAt
import CertiLean.Tactic.Axioms

/-!
# The self call of a reset block meets the size cost

The body

```
let s := oproj[1] p;
jp resetjp t sh := let r := self s q; return r;
let c := isShared p;
cases c | false => jmp resetjp p c | true => inc s; dec p; jmp resetjp ◾ c
```

is the shape of a reset block whose self call on a field of the reset cell runs inside the join
point `resetjp`. `resetBody_callsMeet`: in the counted runtime model (`ReferenceDecrement` as the
decrement), from a state where `p` and `q` read the arguments of a call at the size cost
`SizeCost step base 0 [argument, other] state cost`, every self call of every run of the body is
at a size cost `cost'` with `cost' + step ≤ cost` (`SizeCost.field`: the field `s` of `p` has a
smaller bound, and the increment and the decrement keep the children of every object). So
`exec_restrictCallsAt` restricts the self call of the run to that cost. This is one example; the
theorems it uses hold for every runtime, state and code.

`resetBody_costsMeet`: every signature of `self` whose body is `resetBody` at the parameters `p q`
and whose cost relation is `SizeCost step base 0`, entered at a cost `cost` of that relation, meets
`CostsMeet` at every call of every run, when `self` has the cost `cost - step` at `atCost cost`
and every other callee its constant cost (`CallsMeetAt.mono`, `CostsMeet.of_sizeCost`). This is
the `calls` premise of `callContractBoundWith_closedCall_meetAt` at that signature, for every
program whose signature of `self` has this body.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.Source.Ownership.Invariant

namespace CertiLeanTest.Ownership.ResetSelfCall

/-- The type of every local. -/
def ty : Expr := .const `obj []

/-- `let r := self s q`. -/
def callLet : LetDecl .impure :=
  { fvarId := ⟨`r⟩, binderName := `r, type := ty, value := .fap `self #[.fvar ⟨`s⟩, .fvar ⟨`q⟩] }

/-- The join point `resetjp t sh := let r := self s q; return r`. -/
def resetJoin : FunDecl .impure :=
  .mk ⟨`resetjp⟩ `resetjp
    #[{ fvarId := ⟨`t⟩, binderName := `t, type := ty, borrow := false },
      { fvarId := ⟨`sh⟩, binderName := `sh, type := ty, borrow := false }]
    ty (.let callLet (.return ⟨`r⟩))

/-- The constructor `false` of the shared flag. -/
def falseInfo : CtorInfo := { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- The constructor `true` of the shared flag. -/
def trueInfo : CtorInfo := { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }

/-- The two arms on the shared flag `c`. -/
def sharedCases : Code .impure :=
  .cases ⟨`Bool, ty, ⟨`c⟩,
    #[.ctorAlt falseInfo (.jmp ⟨`resetjp⟩ #[.fvar ⟨`p⟩, .fvar ⟨`c⟩]),
      .ctorAlt trueInfo
        (.inc ⟨`s⟩ 1 true false (.dec ⟨`p⟩ 1 true false none
          (.jmp ⟨`resetjp⟩ #[.erased, .fvar ⟨`c⟩])))]⟩

/-- The reset block. -/
def resetBody : Code .impure :=
  .let { fvarId := ⟨`s⟩, binderName := `s, type := ty, value := .oproj 1 ⟨`p⟩ }
    (.jp resetJoin
      (.let { fvarId := ⟨`c⟩, binderName := `c, type := ty, value := .isShared ⟨`p⟩ }
        sharedCases))

/-- The condition at the self call: a size cost `cost'` with `cost' + step ≤ cost`. -/
def SelfBelow (step base cost : Nat) (f : Name) (arguments : List Value) (state : State) :
    Prop :=
  f = `self → ∃ cost', SizeCost step base 0 arguments state cost' ∧ cost' + step ≤ cost

/-- The join point meets `SelfBelow` from every state where `s` and `q` read the field and the
other argument, with the children of the state at the projection. -/
theorem join_callsMeet (primitives : Primitives) {step base cost : Nat}
    {argument field other : Value}
    {start : State} (entry : SizeCost step base 0 [argument, other] start cost)
    (projection : ObjectProjection 1 argument start start field) (state : State)
    (field_eq : state.read ⟨`s⟩ = some field) (other_eq : state.read ⟨`q⟩ = some other)
    (within : state.heap.ChildrenWithin start.heap) :
    ∀ (first second : Arg .impure) decl values state',
      (JoinEnv.empty.insert resetJoin) ⟨`resetjp⟩ = some decl →
      EvalArgs (model primitives) state [first, second] values →
      bindParams (model primitives) decl.params.toList values state = some state' →
      CallsMeetAt (model primitives) (SelfBelow step base cost) (JoinEnv.empty.insert resetJoin)
        state' decl.value := by
  intro first second decl values state' join arguments binding
  have decl_eq : decl = resetJoin := by
    simp only [JoinEnv.insert, resetJoin, FunDecl.fvarId, beq_self_eq_true, ite_true,
      Option.some.injEq] at join
    exact join.symm
  subst decl_eq
  obtain ⟨value₀, value₁, rfl⟩ : ∃ value₀ value₁ : Value, values = [value₀, value₁] := by
    cases arguments with
    | cons _ rest => cases rest with
      | cons _ rest => cases rest with
        | nil => exact ⟨_, _, rfl⟩
  change some (((model primitives).write state ⟨`t⟩ value₀).write ⟨`sh⟩ value₁) = some state'
    at binding
  cases binding
  change CallsMeetAt (model primitives) (SelfBelow step base cost) (JoinEnv.empty.insert resetJoin)
    ((state.write ⟨`t⟩ value₀).write ⟨`sh⟩ value₁) (.let callLet (.return ⟨`r⟩))
  refine .let (fun f args value_eq values evaluation self_eq => ?_) fun _ _ _ => .return
  simp only [callLet, LetValue.fap.injEq] at value_eq
  obtain ⟨rfl, rfl⟩ := value_eq
  have reads : ∀ name : Name, name ≠ `sh → name ≠ `t →
      ((state.write ⟨`t⟩ value₀).write ⟨`sh⟩ value₁).read ⟨name⟩ = state.read ⟨name⟩ :=
    fun _ sh t => by
      rw [State.read_write_of_name_ne _ _ _ _ sh, State.read_write_of_name_ne _ _ _ _ t]
  cases evaluation with
  | cons fieldArgument rest =>
    cases rest with
    | cons otherArgument rest =>
      cases rest
      cases fieldArgument with
      | fvar fieldRead =>
        cases otherArgument with
        | fvar otherRead =>
          replace fieldRead : State.read ((state.write ⟨`t⟩ value₀).write ⟨`sh⟩ value₁) ⟨`s⟩ =
            some _ := fieldRead
          replace otherRead : State.read ((state.write ⟨`t⟩ value₀).write ⟨`sh⟩ value₁) ⟨`q⟩ =
            some _ := otherRead
          rw [reads _ (by decide) (by decide), field_eq] at fieldRead
          rw [reads _ (by decide) (by decide), other_eq] at otherRead
          cases fieldRead
          cases otherRead
          exact entry.field rfl projection within rfl

/-- The calls of every run of `resetBody` from a state at the size cost `cost` of the arguments
`p` and `q` meet `SelfBelow step base cost`, in the runtime model whose decrement is
`ReferenceDecrement`. -/
theorem resetBody_callsMeet (primitives : Primitives)
    (decrement : primitives.decrement = ReferenceDecrement) {step base cost : Nat}
    {argument other : Value} {state : State}
    (argument_eq : state.read ⟨`p⟩ = some argument) (other_eq : state.read ⟨`q⟩ = some other)
    (entry : SizeCost step base 0 [argument, other] state cost) :
    CallsMeetAt (model primitives) (SelfBelow step base cost) .empty state resetBody := by
  refine .let (fun _ _ value_eq => nomatch value_eq)
    fun (state₁ : State) (field : Value) evaluation => ?_
  obtain ⟨_, object_eq, projection⟩ :=
    (EvalLet.objectProjection_iff _ _ _ ty 1 ⟨`p⟩ _).1 evaluation
  replace object_eq : state.read ⟨`p⟩ = some _ := object_eq
  rw [argument_eq] at object_eq
  cases object_eq
  replace projection : ObjectProjection 1 argument state state₁ field := projection
  have state₁_eq := projection.preservesState
  subst state₁
  refine .joinPoint (.let (fun _ _ value_eq => nomatch value_eq)
    fun (state₂ : State) (flag : Value) evaluation => ?_)
  obtain ⟨_, _, shared⟩ := (EvalLet.isShared_iff _ _ _ ty ⟨`p⟩ _).1 evaluation
  replace shared : IsShared _ (state.write ⟨`s⟩ field) state₂ flag := shared
  have state₂_eq := shared.preservesState
  subst state₂
  have reads : ∀ name : Name, name ≠ `c → name ≠ `s →
      ((state.write ⟨`s⟩ field).write ⟨`c⟩ flag).read ⟨name⟩ = state.read ⟨name⟩ :=
    fun _ c s => by
      rw [State.read_write_of_name_ne _ _ _ _ c, State.read_write_of_name_ne _ _ _ _ s]
  have field_read : ((state.write ⟨`s⟩ field).write ⟨`c⟩ flag).read ⟨`s⟩ = some field := by
    rw [State.read_write_of_name_ne _ _ _ _ (by decide), State.read_write]
    simp
  have other_read := (reads `q (by decide) (by decide)).trans other_eq
  refine .cases fun alternative member => ?_
  change alternative ∈ [_, _] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .jump (join_callsMeet primitives entry projection _ field_read other_read
      (Heap.ChildrenWithin.refl _) _ _)
  · refine .increment fun (value : Value) (incremented : State) _ increment =>
      .decrement fun (value' : Value) (decremented : State) _ decrement' => .jump ?_
    replace increment : Increment value 1 true false _ incremented := increment
    replace decrement' : ReferenceDecrement value' 1 true false none incremented decremented := by
      rw [← decrement]; exact decrement'
    have keeps : ∀ fvarId, decremented.read fvarId =
        ((state.write ⟨`s⟩ field).write ⟨`c⟩ flag).read fvarId := fun fvarId =>
      (decrement'.preserves_read fvarId).trans (increment.preserves_read _ _ _ _ _ _ fvarId)
    exact join_callsMeet primitives entry projection _ ((keeps _).trans field_read)
      ((keeps _).trans other_read)
      ((increment.childrenWithin : incremented.heap.ChildrenWithin state.heap).trans
        decrement'.childrenWithin) _ _

/-- So a run of `resetBody` is a run whose self calls are at a size cost below `cost`. -/
example (primitives : Primitives) (decrement : primitives.decrement = ReferenceDecrement)
    {step base cost : Nat} {argument other : Value} {state : State}
    (argument_eq : state.read ⟨`p⟩ = some argument) (other_eq : state.read ⟨`q⟩ = some other)
    (entry : SizeCost step base 0 [argument, other] state cost)
    (result : ExecResult (model primitives))
    (run : Exec (model primitives) .empty state resetBody result) :
    Exec (Source.withCall (model primitives) fun f vs s s' v =>
        primitives.call f vs s s' v ∧ SelfBelow step base cost f vs s) .empty state resetBody
      (Source.ExecResult.withCall (model primitives) _ result) :=
  exec_restrictCallsAt run (resetBody_callsMeet primitives decrement argument_eq other_eq entry)

section Costs

open CertiLean.EmitC CertiLean.CompCert.V318

/-- The `calls` premise of `callContractBoundWith_closedCall_meetAt` at a signature of `self`
with the body `resetBody`. -/
theorem resetBody_costsMeet {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {signatures : Name → Option (Concrete.Runtime.CountedSignature certified program runtime)}
    {bounds : Concrete.Runtime.CountedSignature certified program runtime → List Value → State →
      Nat → Prop}
    {atCost : Nat → Name → Option (Concrete.Runtime.CountedSignature certified program runtime)}
    {signature : Concrete.Runtime.CountedSignature certified program runtime}
    {pParam qParam : Param .impure} {step base cost : Nat}
    (signature_eq : signatures `self = some signature)
    (bounds_eq : bounds signature = SizeCost step base 0)
    (self_eq : atCost cost `self = some { signature with cost := cost - step })
    (others : ∀ name, name ≠ `self → atCost cost name = signatures name)
    (constant : ∀ name other, name ≠ `self → signatures name = some other →
      ∀ arguments state, bounds other arguments state other.cost)
    (code_eq : signature.callee.code = resetBody)
    (params_eq : signature.callee.declaration.params.toList = [pParam, qParam])
    (p_eq : pParam.fvarId = ⟨`p⟩) (q_eq : qParam.fvarId = ⟨`q⟩)
    (primitives : Primitives) (decrement : primitives.decrement = ReferenceDecrement)
    (R : Name → List Value → State → State → Value → Prop) (values : List Value)
    (callerState state : State) (bounded : bounds signature values callerState cost)
    (binding : bindParams (model { primitives with call := R })
      signature.callee.declaration.params.toList values (Source.Model.enter callerState) =
        some state) :
    CallsMeetAt (model { primitives with call := R })
      (Concrete.Runtime.CostsMeet signatures bounds atCost cost) .empty state
      signature.callee.code := by
  rw [bounds_eq] at bounded
  rw [params_eq] at binding
  have heap_eq : state.heap = callerState.heap := (State.heap_next_of_bindParams binding).1
  obtain _ | ⟨argument, _ | ⟨other, _ | ⟨_, _⟩⟩⟩ := values
  · simp [bindParams] at binding
  · simp [bindParams] at binding
  · have nodup : ([pParam, qParam].map fun parameter => parameter.fvarId.name).Nodup := by
      simp [p_eq, q_eq]
    have argument_eq : state.read ⟨`p⟩ = some argument := by
      rw [← p_eq]
      exact Concrete.Runtime.bindParams_read_of_mem_zip nodup binding (by simp)
    have other_eq : state.read ⟨`q⟩ = some other := by
      rw [← q_eq]
      exact Concrete.Runtime.bindParams_read_of_mem_zip nodup binding (by simp)
    obtain ⟨argument', n, at_eq, size, le⟩ := bounded
    have entry : SizeCost step base 0 [argument, other] state cost :=
      ⟨argument', n, at_eq, by rw [heap_eq]; exact size, le⟩
    rw [code_eq]
    exact (resetBody_callsMeet { primitives with call := R } decrement argument_eq other_eq
      entry).mono fun _ _ _ below =>
        Concrete.Runtime.CostsMeet.of_sizeCost signature_eq bounds_eq self_eq others constant below
  · simp [bindParams] at binding

end Costs

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms join_callsMeet resetBody_callsMeet resetBody_costsMeet

end CertiLeanTest.Ownership.ResetSelfCall
