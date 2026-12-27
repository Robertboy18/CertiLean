/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Module

/-! # Source side of the object-index body

`exec_objectIndex_iff` characterizes the executions, under the default primitives with any partial
application, of a body that binds `getObjTagNat` applied to an erased argument and a local `input`
and returns the result: it returns `.tagged tag` exactly when `objectTag?` reads the tag `tag` of
the value of `input`. `Primitives.closeCalls_nil` shows that closing no declarations gives the
primitives with partial application over the empty global info. `ObjectIndexBody` records a
two-parameter declaration whose body is this call on its second parameter; its lemmas give the
entry frame after binding, the closed executions and the state after leaving the call.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean Compiler.LCNF CertiLean.Runtime

/-- The impure object-index body runs exactly when the concrete primitive reads a constructor tag. -/
theorem exec_objectIndex_iff (partialApply : Name → List Value → State → State → Value → Prop)
    {input : FVarId} {result : LetDecl .impure} {value : Value} {state : State}
    (inputRead : state.read input = some value)
    (call : result.value = .fap ``getObjTagNat #[.erased, .fvar input])
    (joins : JoinEnv) (outcome : ExecResult (Runtime.model { prims with partialApply })) :
    Exec (Runtime.model { prims with partialApply }) joins state
      (.let result (.return result.fvarId)) outcome ↔
    ∃ tag, objectTag? state value = some tag ∧
      outcome = .returned (.tagged tag) (state.write result.fvarId (.tagged tag)) := by
  let runtime := Runtime.model { prims with partialApply }
  have args : EvalArgs runtime state [.erased, .fvar input] [.erased, value] :=
    .cons .erased (.cons (.fvar inputRead) .nil)
  constructor
  · intro execution
    obtain ⟨_, _, evaluated, returned⟩ := (Exec.let_iff ..).1 execution
    rw [call] at evaluated
    obtain ⟨_, actual, step⟩ := evalLet_fap_inv evaluated
    obtain rfl := actual.values_eq args
    obtain ⟨_, _, tag, sameArgs, rfl, read, rfl⟩ := Prim.objTagNat_inv step
    cases sameArgs
    obtain ⟨_, resultRead, same⟩ := (Exec.return_iff ..).1 returned
    obtain rfl := Option.some.inj (resultRead.symm.trans (read_write_same ..))
    exact ⟨tag, read, same⟩
  · rintro ⟨tag, read, rfl⟩
    apply Exec.letStep (state' := state) (value := Value.tagged tag)
    · rw [call]; exact .fullApply args (Prim.objTagNat read)
    exact .return (read_write_same ..)

end CertiLean.Source.Model

namespace CertiLean.Runtime.Primitives

open Lean.Compiler.LCNF CertiLean.Source

/-- Closing no local declarations leaves the primitive call relation unchanged. -/
theorem closeCalls_nil (primitives : Primitives) :
    primitives.closeCalls [] = primitives.withPartialApply (GlobalInfo.ofDecls []) := by
  let runtime := model (primitives.withPartialApply (GlobalInfo.ofDecls []))
  have same : closedCall (rt := runtime) [] primitives.call Model.enter Model.leave = primitives.call := by
    funext function arguments state final value
    apply propext
    exact ⟨fun step => step primitives.call (fun _ _ _ _ _ proof => proof)
      (fun _ absent => nomatch absent), closedCall_prim⟩
  unfold closeCalls
  rw [same]
  rfl

end CertiLean.Runtime.Primitives

namespace CertiLean.Source.Model

open Lean Compiler.LCNF CertiLean.Runtime

/-- The entire two-parameter impure body, including the source of its tag argument. -/
structure ObjectIndexBody (declaration : Decl .impure) where
  ignored : Param .impure
  input : Param .impure
  result : LetDecl .impure
  params_eq : declaration.params.toList = [ignored, input]
  call_eq : result.value = .fap ``getObjTagNat #[.erased, .fvar input.fvarId]
  value_eq : declaration.value = .code (.let result (.return result.fvarId))

/-- Bind the ignored parameter and the object in the fresh call frame. -/
def ObjectIndexBody.entry {declaration} (body : ObjectIndexBody declaration)
    (state : State) (ignoredValue value : Value) : State :=
  ((enter state).write body.ignored.fvarId ignoredValue).write body.input.fvarId value

/-- Binding the two arguments produces this entry frame for any primitive interface. -/
theorem ObjectIndexBody.bind_eq {declaration} (body : ObjectIndexBody declaration)
    (state : State) (ignoredValue value : Value) (primitives : Primitives) :
    bindParams (Runtime.model primitives) declaration.params.toList [ignoredValue, value] (enter state) =
      some (body.entry state ignoredValue value) := by
  rw [body.params_eq]; rfl

/-- A run reads exactly the source tag and writes it to the result local. -/
theorem ObjectIndexBody.closed_exec_iff {declaration} (body : ObjectIndexBody declaration)
    {code} (actual : declaration.value = .code code) (state : State) (ignoredValue value : Value)
    (result : Value) (finalState : State) :
    Exec (Runtime.model (prims.closeCalls [])) .empty (body.entry state ignoredValue value) code
      (.returned result finalState) ↔ ∃ tag, objectTag? state value = some tag ∧ result = .tagged tag ∧
      finalState = (body.entry state ignoredValue value).write body.result.fvarId (.tagged tag) := by
  obtain rfl := DeclValue.code.inj (actual.symm.trans body.value_eq)
  rw [Primitives.closeCalls_nil]
  refine (exec_objectIndex_iff (closurePartialApply (GlobalInfo.ofDecls []))
    (state := body.entry state ignoredValue value) (value := value) (read_write_same ..)
    body.call_eq .empty (.returned result finalState)).trans ?_
  have same : objectTag? (body.entry state ignoredValue value) value = objectTag? state value := by
    cases value <;> rfl
  rw [same]
  constructor
  · rintro ⟨tag, found, returned⟩
    cases returned
    exact ⟨tag, found, rfl, rfl⟩
  · rintro ⟨tag, found, rfl, rfl⟩
    exact ⟨tag, found, rfl⟩

/-- Leaving the call discards the parameter and result locals and restores the caller. -/
theorem ObjectIndexBody.leave_eq {declaration} (body : ObjectIndexBody declaration)
    (state : State) (ignoredValue value result : Value) :
    leave state ((body.entry state ignoredValue value).write body.result.fvarId result) = state := rfl

end CertiLean.Source.Model
