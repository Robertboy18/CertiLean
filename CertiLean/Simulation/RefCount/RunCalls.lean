/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Semantics
public import CertiLean.Runtime.Model
public import CertiLean.Runtime.RefCount.LastReference
public import CertiLean.Simulation.Concrete.Data.RefCount

/-!
# Calls inside a counted run

A counted run (`OwnedPersistentReady`) that calls a function consumes the owned arguments of the
call and binds its result. This module states the contract a call relation must meet for the
caller's owned locals to stay ready across the call, and proves that they do.

* `RunCallsKeep calls name headroom finalHeadroom`: every call of `calls` at `name` leaves the
  caller's locals unchanged, and from a state whose values `arguments ++ frame` are
  `CountedArgumentsReady` and whose counts have room for `headroom` increments (`CountsFit`) it
  returns to a state whose values `result :: frame` are `CountedArgumentsReady` and whose counts
  have room for `finalHeadroom` increments. The empty relation meets it (`runCallsKeep_empty`).
* `CountedArgumentsReady.left`: the values before a frame of `CountedArgumentsReady` values are
  `CountedArgumentsReady`.
* `OwnedPersistentReady.countedArguments`: the values of owned locals with no borrowed and no
  persistent local are `CountedArgumentsReady` (the converse of
  `OwnedPersistentReady.of_countedArguments`).
* `OwnedPersistentReady.call`: after a call of `calls` on the owned locals `argumentIds`, the
  remaining owned locals `owned` and the result local are `OwnedPersistentReady`.
* `EvalArgs.filterMap_read`: the values of variable arguments are the values the state reads for
  them, so the arguments of a call are `argumentIds.filterMap state.read`.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- `RunCallsKeep calls name headroom finalHeadroom`: a call of `calls` at `name` leaves the
locals unchanged, and from counts with room for `headroom` increments it keeps every frame of
`CountedArgumentsReady` values beside its consumed arguments, puts its result in their place and
leaves room for `finalHeadroom` increments (a callee that keeps the increments of its run spends
that room). The room is needed: a count without room saturates (`RefCount.increment`), so a
callee that increments a value and drops it again can return a stuck value. -/
def RunCallsKeep (calls : Lean.Name → List Value → State → State → Value → Prop)
    (name : Lean.Name) (headroom finalHeadroom : Nat) : Prop :=
  ∀ ⦃arguments state finalState result⦄, calls name arguments state finalState result →
    finalState.locals = state.locals ∧
      ∀ frame : List Value, CountedArgumentsReady (arguments ++ frame) state →
        CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state →
          CountedArgumentsReady (result :: frame) finalState ∧
            CertiLean.CompCert.V318.Concrete.Runtime.CountsFit finalHeadroom finalState

/-- The relation with no call meets `RunCallsKeep`. -/
theorem runCallsKeep_empty {name : Lean.Name} {headroom finalHeadroom : Nat} :
    RunCallsKeep (fun _ _ _ _ _ => False) name headroom finalHeadroom :=
  fun _ _ _ _ called => called.elim

/-- The values `arguments` of `CountedArgumentsReady` values `arguments ++ frame` are
`CountedArgumentsReady`. -/
theorem CountedArgumentsReady.left {arguments frame : List Value} {state : State}
    (ready : CountedArgumentsReady (arguments ++ frame) state) :
    CountedArgumentsReady arguments state :=
  ⟨ready.1.sub fun value => by simp only [List.count_append]; omega, ready.2.1, ready.2.2.1,
    ready.2.2.2.1, fun address reaches =>
      ready.2.2.2.2 address (reaches.mono fun _ member => List.mem_append_left _ member)⟩

/-- The values of `OwnedPersistentReady` owned locals with no borrowed and no persistent local are
`CountedArgumentsReady`. -/
theorem OwnedPersistentReady.countedArguments {owned : List Lean.FVarId} {state : State}
    (ready : OwnedPersistentReady owned [] [] state) :
    CountedArgumentsReady (owned.filterMap state.read) state :=
  ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2.1, ready.2.2.2.2.2.2⟩

/-- A call of a relation that is `RunCallsKeep` at the called name, on the owned locals
`argumentIds` from counts with room for its `headroom`, keeps the other owned locals `owned` ready
and makes the result local `resultId` ready beside them. -/
theorem OwnedPersistentReady.call
    {calls : Lean.Name → List Value → State → State → Value → Prop}
    {owned argumentIds : List Lean.FVarId} {state finalState : State} {name : Lean.Name}
    {result : Value} {resultId : Lean.FVarId} {headroom finalHeadroom : Nat}
    (keeps : RunCallsKeep calls name headroom finalHeadroom)
    (called : calls name (argumentIds.filterMap state.read) state finalState result)
    (ready : OwnedPersistentReady (argumentIds ++ owned) [] [] state)
    (fresh : ∀ other ∈ owned, other.name ≠ resultId.name)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state) :
    OwnedPersistentReady (resultId :: owned) [] [] (finalState.write resultId result) := by
  have counted := ready.countedArguments
  rw [List.filterMap_append] at counted
  obtain ⟨locals, frames⟩ := keeps called
  have after := (frames _ counted fits).1
  apply OwnedPersistentReady.of_countedArguments
  have kept : ∀ ids : List Lean.FVarId, (∀ other ∈ ids, other.name ≠ resultId.name) →
      ids.filterMap (finalState.write resultId result).read = ids.filterMap state.read := by
    intro ids
    induction ids with
    | nil => intro _; rfl
    | cons head tail rest =>
        intro distinct
        rw [List.filterMap_cons, List.filterMap_cons,
          State.read_write_of_name_ne _ _ _ _ (distinct head (by simp)),
          show finalState.read head = state.read head from congrFun locals head,
          rest fun other member => distinct other (by simp [member])]
  have reads : (resultId :: owned).filterMap (finalState.write resultId result).read =
      result :: owned.filterMap state.read := by
    simp only [List.filterMap_cons, State.read_write, ↓reduceIte]
    exact congrArg _ (kept owned fresh)
  rw [reads]
  exact after.of_heap_eq rfl rfl

/-- Variable arguments evaluate to the values the state reads for them. -/
theorem _root_.CertiLean.EvalArgs.filterMap_read {primitives : Primitives}
    {state : (model primitives).State} :
    ∀ {argumentIds : List Lean.FVarId} {values : List (model primitives).Value},
      EvalArgs (model primitives) state (argumentIds.map Lean.Compiler.LCNF.Arg.fvar) values →
        values = argumentIds.filterMap (State.read state) := by
  intro argumentIds values evaluation
  generalize arguments_eq : argumentIds.map Lean.Compiler.LCNF.Arg.fvar = arguments at evaluation
  induction evaluation generalizing argumentIds with
  | nil =>
      cases argumentIds with
      | nil => rfl
      | cons _ _ => cases arguments_eq
  | cons head _ rest =>
      cases argumentIds with
      | nil => cases arguments_eq
      | cons argumentId argumentIds =>
          rw [List.map_cons, List.cons.injEq] at arguments_eq
          obtain ⟨rfl, tail_eq⟩ := arguments_eq
          have read : State.read state argumentId = some _ := head.fvar_read
          simp only [List.filterMap_cons, read]
          exact congrArg _ (rest tail_eq)

end CertiLean.Runtime
