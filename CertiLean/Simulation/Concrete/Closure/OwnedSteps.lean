/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Literal
public import CertiLean.Runtime.RefCount.ReleaseReady
public import CertiLean.Simulation.Concrete.Data.Box
public import CertiLean.Simulation.RefCount.RunCalls
public import CertiLean.ToClight.Literal

import all Lean.Compiler.LCNF.Basic

/-!
# Scalar steps and closure applications on owned locals

The source facts of the scalar and application steps of a run on owned locals
(`OwnedLocalsReady`), for every state, owned and borrowed locals and primitives:

* `OwnedLocalsReady.cons_unnamed`: a local that reads a value naming no heap object joins the
  owned locals;
* `unboxLet_unnamed`, `scalarLiteralLet_unnamed` and `taggedBoxLet_unnamed`: `let y := unbox x`
  at the concrete unboxing (`BoxingRefinement`), `let y := l` of an unboxed scalar literal
  (`IsScalarLiteral`, at the concrete literals) and `let y := box x` of `UInt8`, `UInt16` or
  `UInt32` (`taggedBoxType?`) keep the state and give a value that names no heap object, so a
  write of `y` keeps the owned and borrowed locals when `y` is not owned
  (`OwnedLocalsReady.write`) and `y` may join the owned locals (`OwnedLocalsReady.cons_unnamed`);
  so does `let y := n` of a natural literal below `UInt32.size` at the concrete literals of the
  64-bit runtime, whose value is the tagged word `n` (`naturalLiteralLet_unnamed`);
* `EvalLet.closureApply_inv`: the inversion of the evaluation of a closure application;
* `ApplicationsKeepReady applyClosure`: every closure application of `applyClosure` consumes its
  closure and arguments, beside any further values `frame`, from an `ArgumentsReady` worklist and
  returns a result that forms one with `frame`, at the cascade flags `bigs` and `scalars`
  (default `false`). At every value of them the empty relation meets it
  (`applicationsKeepReady_empty`), and so do the applications that keep the state and return a
  tagged word (`applicationsKeepReady_tagged`);
* `OwnedLocalsReady.applyClosure_erased`: at such applications, an application of an owned closure
  to owned arguments and erased values, where the owned locals are the closure, the arguments and
  `rest` up to order, that keeps the reads of the locals, leaves `rest` and the result local
  `OwnedLocalsReady` with no borrowed local; `OwnedLocalsReady.applyClosure` is the case without
  erased values;
* `EvalArgs.perm_erased`: arguments whose variables are the locals `consumed` evaluate to the reads
  of `consumed` and erased values, up to order.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean.Compiler.LCNF

/-- A local that reads a value naming no heap object joins the owned locals. -/
theorem OwnedLocalsReady.cons_unnamed {closures : Bool} {owned borrowed : List Lean.FVarId}
    {state : State} {localId : Lean.FVarId} {value : Value}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (read : state.read localId = some value) (unnamed : ∀ address, value ≠ .heap address) :
    OwnedLocalsReady (localId :: owned) borrowed state closures := by
  have values : (localId :: owned).filterMap state.read = [value] ++ owned.filterMap state.read :=
    List.filterMap_cons_some read
  refine ⟨?_, ready.2.1, ready.2.2.1, ready.2.2.2.1,
    fun borrowedId member address borrowedRead => ?_⟩
  · unfold LocalsReady
    rw [values]
    exact ReleaseReady.append_unnamed ready.1 fun address member =>
      unnamed address (List.mem_singleton.mp member).symm
  · exact (ready.2.2.2.2 borrowedId member address borrowedRead).mono fun _ inOwned => by
      rw [values]
      exact List.mem_append_right _ inOwned

/-- The written local reads the written value. -/
theorem State.read_write_self (state : State) (writtenId : Lean.FVarId) (value : Value) :
    (state.write writtenId value).read writtenId = some value := by
  simp [State.read_write]

/-- `let y := unbox x` at the concrete unboxing keeps the state and gives a scalar, a value that
names no heap object. -/
theorem unboxLet_unnamed {primitives : Primitives} {state evaluated : State} {type : Lean.Expr}
    {valueId : Lean.FVarId} {result : Value} (boxing : BoxingRefinement primitives)
    (step : EvalLet (model primitives) state type (.unbox valueId) evaluated result) :
    evaluated = state ∧ ∀ address, result ≠ .heap address := by
  obtain ⟨_, _, unboxed⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp step
  cases boxing.unbox _ _ _ _ _ unboxed <;> exact ⟨rfl, fun _ => nofun⟩

/-- `let y := l` of an unboxed scalar literal (`IsScalarLiteral`) at the concrete literals keeps the
state and gives a scalar, a value that names no heap object. -/
theorem scalarLiteralLet_unnamed {primitives : Primitives} {limits : RuntimeLimits}
    {state evaluated : State} {type : Lean.Expr} {literal : LitValue} {result : Value}
    (literals : LiteralRefinement primitives limits)
    (scalarLiteral : EmitC.LiteralLowering.IsScalarLiteral literal)
    (step : EvalLet (model primitives) state type (.lit literal) evaluated result) :
    evaluated = state ∧ ∀ address, result ≠ .heap address := by
  have evaluation := literals _ _ _ _ step.literal_inv
  cases scalarLiteral <;> cases evaluation <;> exact ⟨rfl, fun _ => nofun⟩

/-- `let y := n` of a natural literal below `UInt32.size` at the concrete literals of the 64-bit
runtime keeps the state and gives the tagged word `n`, a value that names no heap object. -/
theorem naturalLiteralLet_unnamed {primitives : Primitives} {state evaluated : State}
    {type : Lean.Expr} {literal : Nat} {result : Value}
    (literals : LiteralRefinement primitives RuntimeLimits.lean64)
    (range : literal < UInt32.size)
    (step : EvalLet (model primitives) state type (.lit (.nat literal)) evaluated result) :
    evaluated = state ∧ ∀ address, result ≠ .heap address := by
  have evaluation := literals _ _ _ _ step.literal_inv
  cases evaluation with
  | natImmediate => exact ⟨rfl, fun _ => nofun⟩
  | natMPZ large =>
      rw [smallNatBound_lean64] at large
      exact absurd (Nat.lt_of_lt_of_le range (by decide : UInt32.size ≤ 2 ^ 63))
        (Nat.not_lt.mpr large)

/-- `let y := box x` of `UInt8`, `UInt16` or `UInt32` (`taggedBoxType?`) at the concrete boxing
keeps the state and gives a tagged word, a value that names no heap object. -/
theorem taggedBoxLet_unnamed {primitives : Primitives} {state evaluated : State}
    {type sourceType : Lean.Expr} {valueId : Lean.FVarId} {result : Value}
    (boxing : BoxingRefinement primitives)
    (tagged : CompCert.V318.Concrete.Runtime.taggedBoxType? sourceType = true)
    (step : EvalLet (model primitives) state type (.box sourceType valueId) evaluated result) :
    evaluated = state ∧ ∀ address, result ≠ .heap address := by
  obtain ⟨_, _, boxed⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp step
  cases boxing.box _ _ _ _ _ boxed <;>
    first
    | exact absurd tagged (by decide)
    | exact ⟨rfl, fun _ => nofun⟩

/-- A closure application `let x := f y₁ … yₙ` evaluates by a read of the closure, the evaluation
of the arguments and an application. -/
theorem _root_.CertiLean.EvalLet.closureApply_inv {rt : RuntimeModel}
    {state finalState : rt.State} {type : Lean.Expr} {fvarId : Lean.FVarId}
    {arguments : Array (Arg .impure)} {result : rt.Value}
    (evaluation : EvalLet rt state type (.fvar fvarId arguments) finalState result) :
    ∃ closure values, rt.read state fvarId = some closure ∧
      EvalArgs rt state arguments.toList values ∧
        rt.applyClosure closure values state finalState result := by
  cases evaluation with
  | closureApply read arguments applying => exact ⟨_, _, read, arguments, applying⟩

/-- `ApplicationsKeepReady applyClosure bigs scalars`: every application `applyClosure closure
values state finalState result` from a state where the closure, its arguments and further values
`frame` form an `ArgumentsReady` worklist (at `closures := true` and the flags `bigs` and `scalars`,
default `false`) ends in a state where the result and `frame` form one at the same flags: an
application consumes its closure and arguments, returns an owned result and keeps the values it
does not consume as ready as they were. -/
def ApplicationsKeepReady (applyClosure : Value → List Value → State → State → Value → Prop)
    (bigs scalars : Bool := false) : Prop :=
  ∀ ⦃closure values state finalState result⦄, applyClosure closure values state finalState result →
    ∀ frame : List Value, ArgumentsReady (closure :: values ++ frame) state true bigs scalars →
      ArgumentsReady (result :: frame) finalState true bigs scalars

/-- The relation with no application meets `ApplicationsKeepReady` at every flag. -/
theorem applicationsKeepReady_empty {bigs scalars : Bool} :
    ApplicationsKeepReady (fun _ _ _ _ _ => False) bigs scalars :=
  fun _ _ _ _ _ applied => applied.elim

/-- The applications that keep the state and return a tagged word meet `ApplicationsKeepReady` at
every flag. -/
theorem applicationsKeepReady_tagged {bigs scalars : Bool} :
    ApplicationsKeepReady (fun _ _ state finalState result =>
      finalState = state ∧ ∃ word, result = .tagged word) bigs scalars := by
  intro closure values state finalState result applied frame ready
  obtain ⟨same, word, tagged⟩ := applied
  subst same tagged
  refine ⟨?_, ready.2⟩
  exact ReleaseReady.append_unnamed (extra := [.tagged word])
    (ReleaseReady.sub ready.1 fun value =>
      (List.sublist_append_right (closure :: values) frame).count_le value)
    fun _ member => nomatch List.mem_singleton.mp member

/-- **The application step on owned locals.** At applications that meet `ApplicationsKeepReady`,
an application of the owned closure `closure` to the values `values`, which are the reads of the
owned locals `consumed` and the erased values `extra` up to order, where the owned locals are
`closure`, `consumed` and `rest` up to order, from `OwnedLocalsReady` locals at `closures := true`,
that keeps the reads of the locals, leaves `rest` and the result local `resultId`, when it is none
of `rest`, `OwnedLocalsReady` with no borrowed local, at every value of the flags `bigs` and
`scalars` of the applications. -/
theorem OwnedLocalsReady.applyClosure_erased
    {applyClosure : Value → List Value → State → State → Value → Prop} {bigs scalars : Bool}
    {owned borrowed consumed rest : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : State} {closureValue result : Value} {values extra : List Value}
    (keeps : ApplicationsKeepReady applyClosure bigs scalars)
    (ready : OwnedLocalsReady owned borrowed state true bigs scalars)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name) :
    OwnedLocalsReady (resultId :: rest) [] (finalState.write resultId result) true bigs
      scalars := by
  have before : (extra ++ owned.filterMap state.read).Perm
      (closureValue :: values ++ rest.filterMap state.read) := by
    have moved := perm.filterMap state.read
    rw [List.filterMap_append, List.filterMap_cons_some read, List.cons_append] at moved
    rw [List.cons_append]
    refine (moved.append_left extra).trans (List.perm_middle.trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact (List.perm_append_comm.trans reads.symm).append_right _
  have after := keeps apply _
    ⟨ReleaseReady.perm (ready.1.append_unnamed fun address member => nomatch erased _ member)
      before, ready.2.1, ready.2.2.1, ready.2.2.2.1⟩
  have locals : finalState.read = state.read := funext kept
  have values : (resultId :: rest).filterMap (finalState.write resultId result).read =
      result :: rest.filterMap state.read := by
    rw [List.filterMap_cons_some (State.read_write_self _ _ _), State.filterMap_read_write fresh,
      locals]
  apply OwnedLocalsReady.of_arguments
  rw [values]
  exact after.of_heap_eq rfl rfl

/-- `OwnedLocalsReady.applyClosure_erased` without erased values: an application of the owned
closure `closure` to the reads of the owned locals `consumed`, at every value of the flags `bigs`
and `scalars`. -/
theorem OwnedLocalsReady.applyClosure
    {applyClosure : Value → List Value → State → State → Value → Prop} {bigs scalars : Bool}
    {owned borrowed consumed rest : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : State} {closureValue result : Value} {values : List Value}
    (keeps : ApplicationsKeepReady applyClosure bigs scalars)
    (ready : OwnedLocalsReady owned borrowed state true bigs scalars)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : consumed.filterMap state.read = values)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name) :
    OwnedLocalsReady (resultId :: rest) [] (finalState.write resultId result) true bigs
      scalars :=
  applyClosure_erased (extra := []) keeps ready perm read (by simp [reads]) nofun apply kept fresh

/-- Arguments whose variable arguments are the locals `consumed`, beside erased arguments, evaluate
to the values the state reads for `consumed` and erased values, up to order. -/
theorem _root_.CertiLean.EvalArgs.perm_erased {primitives : Primitives}
    {state : (model primitives).State} :
    ∀ {arguments : List (Arg .impure)} {consumed : List Lean.FVarId}
      {values : List (model primitives).Value},
      EvalArgs (model primitives) state arguments values →
        arguments.filter (· != .erased) = consumed.map .fvar →
          ∃ extra : List Value, values.Perm (consumed.filterMap (State.read state) ++ extra) ∧
            ∀ value ∈ extra, value = Value.erased := by
  intro arguments consumed values evaluation arguments_eq
  induction evaluation generalizing consumed with
  | nil =>
      cases consumed with
      | nil => exact ⟨[], .refl _, nofun⟩
      | cons _ _ => cases arguments_eq
  | cons head _ rest =>
      cases head with
      | erased =>
          rw [List.filter_cons_of_neg (by decide)] at arguments_eq
          obtain ⟨extra, perm, erased⟩ := rest arguments_eq
          exact ⟨Value.erased :: extra, (perm.cons _).trans List.perm_middle.symm,
            fun value member => (List.mem_cons.mp member).elim id (erased value)⟩
      | fvar read =>
          cases consumed with
          | nil => cases arguments_eq
          | cons argumentId consumed =>
              rw [List.filter_cons_of_pos rfl, List.map_cons, List.cons.injEq] at arguments_eq
              obtain ⟨same, tail_eq⟩ := arguments_eq
              cases same
              have read : State.read state _ = some _ := read
              obtain ⟨extra, perm, erased⟩ := rest tail_eq
              refine ⟨extra, ?_, erased⟩
              simp only [List.filterMap_cons, read, List.cons_append]
              exact perm.cons _

end CertiLean.Runtime
