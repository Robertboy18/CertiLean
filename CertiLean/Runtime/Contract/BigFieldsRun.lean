/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigFields
import CertiLean.Runtime.PartialApply

/-!
# Runs that keep the heap fields of constructor objects

A run of a body with no `del` and no `oset` keeps the heap fields of the constructor objects below
the frontier of its first state (`FieldsKeptBelow`), on top of the big numbers there
(`MpzKeptBelow`). This module proves it for every program and run:

* `Primitives.KeepsBigFields`: every step of the primitives other than a deletion keeps the heap
  fields below the frontier; the source primitives do (`Source.Model.prims_keepsBigFields`, with the
  modeled externs `Source.Model.Prim.fieldsKeptBelow`), and so do they with the concrete partial
  application (`Primitives.KeepsBigFields.withPartialApply`);
* `CertiLean.EvalLet.fieldsKeptBelow`: every `let` evaluation over such primitives keeps them;
* `CertiLean.Exec.keepsBigFields`: every run of `del`-free and `oset`-free code over primitives
  that keep the big numbers and the heap fields keeps the heap below its frontier, the big numbers
  and the heap fields below the frontier of its first state (`CertiLean.Exec.keepsSetFree`);
* `Primitives.KeepsBigFields.closedCall`: so do the primitives whose calls are closed calls of
  declarations with bodies that have no `del` and no `oset`;
* `State.KeepsBigBelow.fieldsBig`: the steps of such runs keep the invariant
  `State.HeapBelowNext ∧ State.DropsBig drops ∧ State.FieldsBig projected`;
  `State.BigFieldParams`, `State.FieldsBig.of_enter_bindParams`: the entry of a callee has
  `State.FieldsBig projected` from arguments whose objects at the projected parameters have only
  big numbers in their heap fields.
-/

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- Every state keeps its own frontier and the heap fields below it. -/
theorem FieldsKeptBelow.refl (state : State) : FieldsKeptBelow state state :=
  (FieldsKept.refl state).below (Nat.le_refl _)

/-- Every literal evaluation keeps the heap fields below the frontier: a large natural and a
string allocate at the frontier, the other literals keep the state. -/
theorem LiteralEvaluation.fieldsKeptBelow {limits : RuntimeLimits} {literal : LitValue}
    {state later : State} {value : Value}
    (evaluation : LiteralEvaluation limits literal state later value) :
    FieldsKeptBelow state later := by
  cases evaluation with
  | natMPZ | string => exact State.allocate_fieldsKeptBelow _ _
  | _ => exact FieldsKeptBelow.refl _

/-- Every source non-final decrement keeps the heap fields below the frontier: it changes the
count of one object at most. -/
theorem DecrementNonfinal.fieldsKeptBelow {value : Value} {check persistent : Bool}
    {objects : Option Nat} {state later : State}
    (decrement : DecrementNonfinal value check persistent objects state later) :
    FieldsKeptBelow state later := by
  cases decrement with
  | persistent | taggedChecked => exact FieldsKeptBelow.refl _
  | heap lookup _ =>
      exact FieldsKept.below (FieldsKept.replaceObject lookup fun _ field => field) (Nat.le_refl _)

/-- **The modeled externs keep the heap fields.** Every step of `Source.Model.Prim` keeps the heap
fields below the frontier: it keeps the state, evaluates a `Nat` or `Int` result that is tagged or
allocated at the frontier, or increments a retained argument; `Int.natAbs` first increments and
drops its argument (`Increment.fieldsKeptBelow`, `DecrementNonfinal.fieldsKeptBelow`). -/
theorem _root_.CertiLean.Source.Model.Prim.fieldsKeptBelow {name : Name} {values : List Value}
    {state later : State} {result : Value}
    (step : Source.Model.Prim name values state later result) : FieldsKeptBelow state later := by
  induction step with
  | natAdd _ _ literal | natSub _ _ literal | natMul _ _ literal | natDiv _ _ literal
    | natLand _ _ literal | natLor _ _ literal | natXor _ _ literal
    | natShiftRight _ _ _ literal =>
      exact literal.fieldsKeptBelow
  | intOfNat _ evaluated =>
      rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact FieldsKeptBelow.refl _
      · exact State.allocate_fieldsKeptBelow _ _
  | intArith _ _ evaluated =>
      unfold Source.Model.IntOp.Result at evaluated
      split at evaluated
      · exact evaluated.2.fieldsKeptBelow
      · rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact FieldsKeptBelow.refl _
        · exact State.allocate_fieldsKeptBelow _ _
  | natMod _ _ evaluated =>
      unfold Source.Model.NatModResult at evaluated
      split at evaluated
      · exact evaluated.2.fieldsKeptBelow
      · exact evaluated.fieldsKeptBelow
  | intNatAbs _ kept literal =>
      refine FieldsKeptBelow.trans ?_ literal.fieldsKeptBelow
      unfold Source.Model.NatAbsKept at kept
      split at kept
      · split at kept
        · obtain ⟨_, increment, drop⟩ := kept
          exact increment.fieldsKeptBelow.trans drop.fieldsKeptBelow
        · subst kept
          exact FieldsKeptBelow.refl _
      · subst kept
        exact FieldsKeptBelow.refl _
  | cAlias _ _ _ inner => exact inner
  | _ => exact FieldsKeptBelow.refl _

/-- `primitives.KeepsBigFields`: every step of the primitives `primitives` other than a deletion,
from a state below its heap frontier, keeps the frontier and the heap fields of the constructor
objects below it (`FieldsKeptBelow`). -/
structure Primitives.KeepsBigFields (primitives : Primitives) : Prop where
  /-- Literals keep the heap fields. -/
  literal : ∀ {literal state state' value}, primitives.literal literal state state' value →
    state.HeapBelowNext → FieldsKeptBelow state state'
  /-- Calls keep the heap fields. -/
  call : ∀ {name arguments state state' result},
    primitives.call name arguments state state' result → state.HeapBelowNext →
      FieldsKeptBelow state state'
  /-- Partial applications keep the heap fields. -/
  partialApply : ∀ {name arguments state state' result},
    primitives.partialApply name arguments state state' result → state.HeapBelowNext →
      FieldsKeptBelow state state'
  /-- Closure applications keep the heap fields. -/
  applyClosure : ∀ {closure arguments state state' result},
    primitives.applyClosure closure arguments state state' result → state.HeapBelowNext →
      FieldsKeptBelow state state'
  /-- Resets keep the heap fields. -/
  reset : ∀ {fields object state state' result},
    primitives.reset fields object state state' result → state.HeapBelowNext →
      FieldsKeptBelow state state'
  /-- Reuses keep the heap fields. -/
  reuse : ∀ {object info updateHeader arguments state state' result},
    primitives.reuse object info updateHeader arguments state state' result →
      state.HeapBelowNext → FieldsKeptBelow state state'
  /-- Boxing keeps the heap fields. -/
  box : ∀ {type value state state' result}, primitives.box type value state state' result →
    state.HeapBelowNext → FieldsKeptBelow state state'
  /-- Unboxing keeps the heap fields. -/
  unbox : ∀ {type value state state' result}, primitives.unbox type value state state' result →
    state.HeapBelowNext → FieldsKeptBelow state state'
  /-- Decrements keep the heap fields. -/
  decrement : ∀ {value count check persistent objects state state'},
    primitives.decrement value count check persistent objects state state' →
      state.HeapBelowNext → FieldsKeptBelow state state'

/-- **The source primitives keep the heap fields.** Every step of `Source.Model.prims` other than
a deletion keeps the heap fields below the frontier: literals and modeled externs
(`LiteralEvaluation.fieldsKeptBelow`, `CertiLean.Source.Model.Prim.fieldsKeptBelow`), boxes (a
tagged box keeps the state, the others allocate at the frontier), unboxing (it keeps the state) and
every reference decrement (`ReferenceDecrement.fieldsKeptBelow`); its partial applications,
closure applications, `reset` and `reuse` are empty. -/
theorem _root_.CertiLean.Source.Model.prims_keepsBigFields :
    Source.Model.prims.KeepsBigFields where
  literal step _ := LiteralEvaluation.fieldsKeptBelow step
  call step _ := Source.Model.Prim.fieldsKeptBelow step
  partialApply step := False.elim step
  applyClosure step := False.elim step
  reset step := False.elim step
  reuse step := False.elim step
  box step _ := by
    cases step with
    | uint8 | uint16 | uint32 => exact FieldsKeptBelow.refl _
    | _ => exact State.allocate_fieldsKeptBelow _ _
  unbox step _ := by
    rw [UnboxEvaluation.preservesState step]
    exact FieldsKeptBelow.refl _
  decrement step _ := ReferenceDecrement.fieldsKeptBelow step

/-- Primitives that keep the heap fields keep them with the partial applications of `globals`
(`Primitives.withPartialApply`): a partial application allocates its closure at the frontier
(`State.allocate_fieldsKeptBelow`). -/
theorem Primitives.KeepsBigFields.withPartialApply {primitives : Primitives}
    (keeps : primitives.KeepsBigFields) (globals : GlobalInfo) :
    (primitives.withPartialApply globals).KeepsBigFields :=
  { keeps with
    partialApply := fun ⟨_, _, _, application⟩ _ => by
      rw [application.state_eq]
      exact State.allocate_fieldsKeptBelow _ _ }

/-- **A `let` evaluation keeps the heap fields.** Every evaluation of a `let` value in the counted
runtime model whose primitives keep the heap fields (`Primitives.KeepsBigFields`) keeps them below
the frontier (`FieldsKeptBelow`) from a state below its heap frontier: a constructor allocates at
the frontier (`State.allocate_fieldsKeptBelow`), erased values, projections and sharing tests keep
the state, and the other values are steps of the primitives. -/
theorem _root_.CertiLean.EvalLet.fieldsKeptBelow {primitives : Primitives}
    (fieldsKeep : primitives.KeepsBigFields) {state state' : (model primitives).State} {type : Expr}
    {value : LetValue .impure} {result : (model primitives).Value}
    (evaluated : EvalLet (model primitives) state type value state' result)
    (bounded : state.HeapBelowNext) : FieldsKeptBelow state state' := by
  cases evaluated with
  | literal step => exact fieldsKeep.literal step bounded
  | erased => exact FieldsKeptBelow.refl _
  | closureApply _ _ step => exact fieldsKeep.applyClosure step bounded
  | constructor _ allocation =>
      change ConstructorAllocation _ _ _ _ _ at allocation
      unfold ConstructorAllocation at allocation
      split at allocation
      · rw [allocation.1]
        exact FieldsKeptBelow.refl _
      · have equal : (state.allocateConstructor _ _).1 = state' := congrArg Prod.fst allocation
        rw [← equal]
        exact State.allocate_fieldsKeptBelow _ _
  | objectProjection _ projection =>
      rw [ObjectProjection.preservesState projection]
      exact FieldsKeptBelow.refl _
  | usizeProjection _ projection =>
      rw [USizeProjection.preservesState projection]
      exact FieldsKeptBelow.refl _
  | scalarProjection _ projection =>
      rw [ScalarProjection.preservesState projection]
      exact FieldsKeptBelow.refl _
  | fullApply _ step => exact fieldsKeep.call step bounded
  | partialApply _ step => exact fieldsKeep.partialApply step bounded
  | reset _ step => exact fieldsKeep.reset step bounded
  | reuse _ _ step => exact fieldsKeep.reuse step bounded
  | box _ step => exact fieldsKeep.box step bounded
  | unbox _ step => exact fieldsKeep.unbox step bounded
  | isShared _ step =>
      rw [IsShared.preservesState step]
      exact FieldsKeptBelow.refl _

/-- **A run keeps the big numbers and the heap fields.** Every run of the counted runtime model
whose primitives keep the big numbers (`Primitives.KeepsBig`) and the heap fields
(`Primitives.KeepsBigFields`), of code with no `del` and no `oset` in a join environment with
neither (`DelFree`, `SetFree`) from a state below its heap frontier, ends in a state below its heap
frontier that keeps the big numbers (`MpzKeptBelow`) and the heap fields (`FieldsKeptBelow`) below
the frontier of the first state, and it is a run under every call relation that contains the calls
of the primitives from the states below their heap frontier that keep them. Writes keep the heap,
`let` evaluations keep both (`CertiLean.EvalLet.keepsBigBelow`,
`CertiLean.EvalLet.fieldsKeptBelow`), and so do the `size_t`, scalar and tag stores, the
increments and the decrements. It holds for every program and run
(`CertiLean.Exec.keepsSetFree`). -/
theorem _root_.CertiLean.Exec.keepsBigFields {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) (fieldsKeep : primitives.KeepsBigFields)
    {joins : JoinEnv} {state : State} {code : Code .impure} {result : ExecResult (model primitives)}
    (execution : Exec (model primitives) joins state code result) (free : DelFree code)
    (joinsFree : joins.DelFree) (setFree : SetFree code) (joinsSetFree : joins.SetFree)
    (bounded : state.HeapBelowNext) :
    (State.HeapBelowNext result.state ∧ MpzKeptBelow state result.state ∧
        FieldsKeptBelow state result.state) ∧
      ∀ calls : Source.CallRel (model primitives),
        (∀ name values later after value, later.HeapBelowNext →
          MpzKeptBelow state later ∧ FieldsKeptBelow state later →
          primitives.call name values later after value → calls name values later after value) →
        Exec (Source.withCall (model primitives) calls) joins state code
          (Source.ExecResult.withCall (model primitives) calls result) := by
  have below : ∀ {first second : State}, first.KeepsBigBelow second →
      (first.HeapBelowNext → FieldsKeptBelow first second) → first.HeapBelowNext →
        second.HeapBelowNext ∧ MpzKeptBelow first second ∧ FieldsKeptBelow first second :=
    fun keeps fields bounded => ⟨(keeps bounded).1, (keeps bounded).2.1, fields bounded⟩
  exact CertiLean.Exec.keepsSetFree (rt := model primitives) State.HeapBelowNext
    (fun first second => MpzKeptBelow first second ∧ FieldsKeptBelow first second)
    (fun state => ⟨MpzKeptBelow.refl state, FieldsKeptBelow.refl state⟩)
    (fun first second => ⟨first.1.trans second.1, first.2.trans second.2⟩)
    (fun fvarId value bounded =>
      ⟨bounded, (State.write_mpzKept _ fvarId value).below (Nat.le_refl _),
        Nat.le_refl _, fun _ _ found lookup =>
          ⟨found, State.write_heap _ fvarId value ▸ lookup, fun _ field => field⟩⟩)
    (fun evaluated =>
      below (evaluated.keepsBigBelow primitivesKeep) (evaluated.fieldsKeptBelow fieldsKeep))
    (fun set => below (USizeSet.keepsBigBelow set) fun _ => set.fieldsKeptBelow)
    (fun set => below (ScalarSet.keepsBigBelow set) fun _ => set.fieldsKeptBelow)
    (fun set => below (SetTag.keepsBigBelow set) fun _ => set.fieldsKeptBelow)
    (fun step => below (Increment.keepsBigBelow step) fun _ => step.fieldsKeptBelow)
    (fun step => below (primitivesKeep.decrement step) (fieldsKeep.decrement step)) execution
    (.inr ⟨setFree, joinsSetFree⟩) (.inr ⟨free, joinsFree⟩) bounded


/-- Binding parameters in the fresh frame `Source.Model.enter state` keeps the heap and the frontier
of `state` (`CertiLean.bindParams_keeps`). -/
theorem State.enter_bindParams_heap {primitives : Primitives} {parameters : List (Param .impure)}
    {arguments : List Value} {state bound : State}
    (binding :
      CertiLean.bindParams (model primitives) parameters arguments
        (Source.Model.enter state) = some bound) :
    bound.heap = state.heap ∧ bound.next = state.next :=
  (CertiLean.bindParams_keeps (holds := fun _ => True)
    (keeps := fun (first second : State) => second.heap = first.heap ∧ second.next = first.next)
    (fun _ => ⟨rfl, rfl⟩)
    (fun first second => ⟨second.1.trans first.1, second.2.trans first.2⟩)
    (fun _ _ _ => ⟨trivial, rfl, rfl⟩) binding trivial).2

/-- **Closed calls keep the big numbers and the heap fields.** When the primitives keep the big
numbers and the heap fields, the calls `prim` keep them and no body of a module `P` has a `del` or
an `oset` (`DelFree`, `SetFree`), the primitives whose calls `calls` are closed calls of `P` over
`prim` keep them: a call of a declaration of `P` binds its parameters on the caller's heap
(`State.enter_bindParams_heap`) and runs the body, whose calls keep them by induction
(`Source.closedCall_induction`, `CertiLean.Exec.keepsBigFields`), and it ends at the heap and
frontier of the body and the locals of the caller. -/
theorem Primitives.KeepsBigFields.closedCall {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) (fieldsKeep : primitives.KeepsBigFields)
    {prim : Source.CallRel (model primitives)}
    (primKeep :
      ∀ {name arguments} {state state' : State} {result},
        prim name arguments state state' result →
          state.KeepsBigBelow state' ∧ (state.HeapBelowNext → FieldsKeptBelow state state'))
    {P : List (Decl .impure)}
    (free :
      ∀ d ∈ P, ∀ body, d.value = .code body →
        CertiLean.DelFree body ∧ CertiLean.SetFree body)
    {calls : Source.CallRel (model primitives)}
    (closed :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        Source.closedCall (rt := model primitives) P prim Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    Primitives.KeepsBig { primitives with call := calls } ∧
      Primitives.KeepsBigFields { primitives with call := calls } := by
  have keepsCalls : ∀ {name arguments} {state state' : State} {result},
      calls name arguments state state' result →
        state.KeepsBigBelow state' ∧ (state.HeapBelowNext → FieldsKeptBelow state state') := by
    intro _ _ _ _ _ called
    refine Source.closedCall_induction (rt := model primitives)
      (T := fun _ _ state state' _ =>
        State.KeepsBigBelow state state' ∧ (state.HeapBelowNext → FieldsKeptBelow state state'))
      (fun _ _ _ _ _ primitive => primKeep primitive) ?_ (closed _ _ _ _ _ called)
    intro inner _ innerKeep d member body valueEq _ state entryState _ bodyState binding execution
    have entry := State.enter_bindParams_heap binding
    have run := fun bounded : state.HeapBelowNext =>
      (CertiLean.Exec.keepsBigFields
        (primitives := { primitives with call := inner })
        { primitivesKeep with call := fun call => (innerKeep _ _ _ _ _ call).1 }
        { fieldsKeep with call := fun call => (innerKeep _ _ _ _ _ call).2 } execution
        (free d member body valueEq).1 CertiLean.JoinEnv.empty_delFree
        (free d member body valueEq).2 CertiLean.JoinEnv.empty_setFree
        fun address object lookup => by
          rw [entry.1] at lookup
          rw [entry.2]
          exact bounded address object lookup).1
    have under : ∀ {candidate : Address}, candidate < state.next → candidate < entryState.next :=
      fun below => by
        rw [entry.2]
        exact below
    refine ⟨fun bounded => ?_, fun bounded => ?_⟩
    · obtain ⟨below, keeps, -⟩ := run bounded
      refine ⟨below, ⟨Nat.le_trans (Nat.le_of_eq entry.2.symm) keeps.1,
        fun candidate lower found lookup => ?_⟩, fun _ => rfl⟩
      obtain ⟨before, beforeLookup, keep⟩ := keeps.2 (under lower) lookup
      rw [entry.1] at beforeLookup
      exact ⟨before, beforeLookup, keep⟩
    · obtain ⟨-, -, fields⟩ := run bounded
      refine ⟨Nat.le_trans (Nat.le_of_eq entry.2.symm) fields.1,
        fun candidate lower found lookup => ?_⟩
      obtain ⟨before, beforeLookup, keep⟩ := fields.2 (under lower) lookup
      rw [entry.1] at beforeLookup
      exact ⟨before, beforeLookup, keep⟩
  exact ⟨{ primitivesKeep with call := fun called => (keepsCalls called).1 },
    { fieldsKeep with call := fun called => (keepsCalls called).2 }⟩

/-- A step that keeps the big numbers below the frontier and the locals (`State.KeepsBigBelow`) and
the heap fields below the frontier (`FieldsKeptBelow`) keeps the heap below its frontier,
`State.DropsBig drops` and `State.FieldsBig projected` (`State.DropsBig.of_kept`,
`State.FieldsBig.of_kept`). -/
theorem State.KeepsBigBelow.fieldsBig {state later : State} (keeps : state.KeepsBigBelow later)
    (fields : state.HeapBelowNext → FieldsKeptBelow state later) {drops projected : List FVarId}
    (fact : state.HeapBelowNext ∧ state.DropsBig drops ∧ state.FieldsBig projected) :
    later.HeapBelowNext ∧ later.DropsBig drops ∧ later.FieldsBig projected :=
  have kept := keeps fact.1
  ⟨kept.1, fact.2.1.of_kept (fun objectId _ => kept.2.2 objectId) kept.2.1,
    fact.2.2.of_kept (fun objectId _ => kept.2.2 objectId) kept.2.1 (fields fact.1)⟩

/-- `state.BigFieldParams projected parameters arguments`: every argument of `arguments` that binds
a parameter of `parameters` with the name of a local of `projected` (in the order of `List.zip`) is
`State.BigFieldsAt` in `state` at each of its heap addresses. -/
def State.BigFieldParams (state : State) (projected : List FVarId)
    (parameters : List (Param .impure)) (arguments : List Value) : Prop :=
  ∀ pair ∈ parameters.zip arguments, (∃ objectId ∈ projected, objectId.name = pair.1.fvarId.name) →
    ∀ ⦃address : Address⦄, pair.2 = .heap address → state.BigFieldsAt address

/-- **Binding parameters keeps the heap fields at the projected locals.** Binding parameters to
arguments that are `State.BigFieldParams projected` in `state` keeps `State.FieldsBig projected`:
each write binds an argument (`State.FieldsBig.write`) and keeps the heap and the frontier. -/
theorem State.FieldsBig.of_bindParams {primitives : Primitives} {projected : List FVarId} :
    ∀ {parameters : List (Param .impure)} {arguments : List Value} {state bound : State},
      CertiLean.bindParams (model primitives) parameters arguments state = some bound →
      state.FieldsBig projected → state.BigFieldParams projected parameters arguments →
        bound.FieldsBig projected
  | [], [], _, _, binding, big, _ => by
      cases Option.some.inj binding
      exact big
  | [], _ :: _, _, _, binding, _, _ => by simp [CertiLean.bindParams] at binding
  | _ :: _, [], _, _, binding, _, _ => by simp [CertiLean.bindParams] at binding
  | parameter :: _, value :: _, _, _, binding, big, arguments => by
      simp only [CertiLean.bindParams] at binding
      refine State.FieldsBig.of_bindParams binding (big.write ?_) ?_
      · intro objectId member same address heap
        exact arguments (parameter, value) List.mem_cons_self ⟨objectId, member, same⟩ heap
      · intro pair member named address heap
        exact arguments pair (List.mem_cons_of_mem _ member) named heap

/-- **The entry of a callee has the heap fields at the projected locals.** Binding parameters to
arguments that are `State.BigFieldParams projected` in `state`, in the fresh frame
`Source.Model.enter state` (no local), gives `State.FieldsBig projected`
(`State.FieldsBig.of_bindParams`). -/
theorem State.FieldsBig.of_enter_bindParams {primitives : Primitives} {projected : List FVarId}
    {parameters : List (Param .impure)} {arguments : List Value} {state bound : State}
    (binding :
      CertiLean.bindParams (model primitives) parameters arguments
        (Source.Model.enter state) = some bound)
    (big : state.BigFieldParams projected parameters arguments) : bound.FieldsBig projected :=
  State.FieldsBig.of_bindParams binding
    (fun _ _ _ read => by simp [Source.Model.enter, State.read] at read) big

end CertiLean.Runtime
