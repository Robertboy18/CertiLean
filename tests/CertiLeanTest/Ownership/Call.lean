/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.Enter
import CertiLean.Contract.Ownership.ModelCalls
import CertiLean.Source.Ownership.TreeValues
import CertiLeanTest.Ownership.Backed
import CertiLeanTest.Ownership.Generated

/-!
# Instances of `OwningCall` and `Tracks.check_owningCall`

* `moveLogical`, `moveCounted`: primitive sets whose calls return their one argument and change
  no state (the callee keeps the reference it owns in the result); the logical calls of
  `moveLogical primitives ok` return only values that meet `ok`.
* `move_owning`: they meet `OwningCall` when the callee owns its argument, the non-vacuity instance
  of the contract.
* `letCallObjMove_step`: `Tracks.check_owningCall` at `let s := g p; dec s; unreachable` from
  `ownedP` on `oneCell`, where `g` owns `p` (`callCtx false`): the checker continues at
  `dec s; unreachable`, the counted call has an outcome, and `Tracks` holds after it with the
  token of `p` moved to `s`.
* `letCallObjMoveDecUnreach_lifted`: `Tracks.lift_finalTree` at the same body
  (`FinalTree.owningCall` with the borrow flags of `callCtx false`): the logical run, in which `s`
  reads `.heap 0`, lifts to a counted run that also reaches `unreachable`.
* `wrapLogical`, `wrapCounted`, `wrap_owning`: a callee that allocates a new object holding its
  owned argument meets `OwningCall` (`OwningCall.allocate`), and
  `letCallObjWrapDecUnreach_lifted` lifts the same body with it.
* `oneCell_return_extra`: `Final.check_tokens` at `return p` from `ownedP`: the tokens left at
  the return are the value `.heap 0` of `p` (the result's token, which a callee body returns).
* `oneCell_return_owned`: `Tracks.lift_finalReturned` at the same body: the counted run returns
  `.heap 0` with its token among the tokens at the end (`LiftedOwned true`).
* `oneCell_tracks_enter`: `Tracks.enter` for a callee with the one owned parameter `ownedParam`
  called with `.heap 0` from `oneCell`, where the caller holds its token: `Tracks` holds at the
  callee's entry state `paramState [ownedParam]` in the fresh frame.
* `move_closed`: `OwningStep.closedCall` for the calls of `moveLogical` closed over no
  declarations, at every condition on the results and every precondition on the arguments.
* `oneCell_grows_trans`: `State.Grows.trans` from `oneCell` (its premise `HeapBelowNext` holds).
* `oneCell_grows_leave`: `State.Grows.leave` from an entry state with the heap of `oneCell`.
* `oneCell_tracks_enter_present`: `Tracks.enter_present` at the same call, with the presence of
  the counted entry state.
* `oneCell_entry_dropFront`: `Entry.dropFront` drops the token of `oneCell`.
* `ownedParam_tokens`: `boundTokens_paramVar_sublist` and `Entry.of_sublist` turn the caller's
  `Entry` for the owned values of `ownedParam` into the one `Tracks.enter` asks.
* `oneCell_objectsPresent_leave`: `ObjectsPresent.leave` back in `oneCell` from a callee that
  changed nothing.
* `oneCell_alivePresent`: `ObjectsPresent.alivePresent` at `oneCell` and the checker state of
  `ownedParam`.
* `oneCell_objectsPresent_enter`: `ObjectsPresent.enter` at the entry of a callee from `oneCell`.
* `identity_owningStep`: `OwningStep.ofTree` (so `OwningStep.ofLift`) at the callee with the one
  owned parameter `ownedParam` and the body `return p`, from every logical state and at every
  argument (an object, a scalar or a tagged value: the result need not be an object), under
  `moveCounted`.
* `forwardBody`, `forwardDecl`, `forward_closed`: `OwningCall.closedShaped` at the program of the
  one declaration `forward p := let s := g p; return s` at the type `obj`, `tobj` or `UInt8`, which
  the checker accepts, over the calls of `moveLogical` whose results meet a condition `ok` under
  which a result is an object, tagged only at `tobj`, at a reference type and no heap reference at
  `UInt8`: every closed call of the program meets `OwningCall` against the counted calls of
  `moveCounted` closed over it and returns a value that meets `ok`. Three `example`s: at `obj` with
  heap results, at `tobj` with every object as a result, so a callee that returns a tagged value
  (a boxed scalar) at `tobj`, and at `UInt8` with every value that is not a heap reference, so an
  owning call at a type that is not a reference.
* `forward_typed`: `OwningCall.closedLeaf` (so `OwningCall.closedTyped`) at the same program, at
  arguments that fit the parameter's type when the function is `forward`: the body applies only
  `g`, which is no declaration. One `example` at `obj` and one heap reference.
* `forward_flags`: the borrow flags `[false]` are those of the parameters of `[forwardDecl ty]`,
  so `declArgs_ofFlags` gives the premise `hdecl` of `OwningCall.closedChecked` there.
* `ownedP_dec_checked`, `ownedP_decReturn_rejected`: from `ownedP`, whose `p` is not definite
  (a `tobj` that may hold a tagged value), the checker accepts a checked `dec p`, where
  `checkCodeWithFuel_dec_checked` applies, and rejects the unchecked `dec p` of `decReturn`
  (`uncheckedOnScalar`).
* `decReturn_checked`, `tagged_checked`: `DecsChecked` at `decReturn` from `oneCell` (`p` holds
  an object) and at a checked `dec` of any state; an `example` gives the latter by
  `Final.decsChecked` from `ownedP_dec_checked`, another lifts the run of `decReturn` from
  `oneCell_token_entry` by `Entry.lift_finalTagged`.
* `decReturn_childrenPresent`: `Final.exec_childrenPresent` at the counted run of `dec p; return p`
  from `oneCell` that frees cell 0 (premises from `oneCell_token_entry` and `oneCell_children`).
* `oneCell_return_grows`: `Holds.exec_final` at `return p`, which the checker accepts from `ownedP`,
  on `oneCell`.
* `constant_owning`: the calls of `constantPrimitives` (state unchanged, result `box(0)`) meet
  `OwningCall` at every owned and borrowed value: the callee drops what it owns.
* `oneCell_scalarCall`: `Tracks.consumeCall` at `let n := g p` of the scalar type `UInt8` from
  `ownedP` on `oneCell`, where `g` owns `p` and returns `box(0)`: the result is not a heap
  reference, so `Tracks` holds with `n` a scalar and the token of `p` gone.
* `letCallScalar`, `letCallScalarUnreach_lifted`: `Tracks.lift_finalTree` at
  `let n := g p; unreachable` of type `UInt8` (`FinalTree.owningCall` at a type that is not a
  reference) under the same calls: the logical run lifts to a counted run. An `example` gives
  the tree of `let n := g p; unreachable` by `FinalTree.ofShape` (`finalShape` with `scalar g`,
  by `decide`), and another that of the same body with `g` of the class `persistent`
  (`FinalTree.call`, `CallPremise`).
* `slotSetBody`: `FinalTree.ofShape` and `finalShape_typed` at
  `let n := 5; let u := 7; let s := S; uset s[0] := u; sset s[1, 0] := n; return s`, which
  `finalShape` accepts from no fresh variable (by `decide`): field sets into the object that the
  body allocates.
* An `example` of `ArgsTyped.bind` at `ownedParam` bound to an object.
* `example`s of `ModelClass.premise` at `Nat.decEq` (`persistent`) and `USize.toNat` (`tagged`)
  under the source model, of `NatComparison.prim_of_rep` at `Nat.decLt` on `1` and `2`, and of
  `NumberDomain.rep_counted` at `1`.
* `letDecEq`: `FinalTree.ofShape` at `let b := Nat.decEq p p; unreachable` under the source model,
  with `Nat.decEq` of the class `persistent` (`ModelClass.premise`).
* `sameDecl`, `sameProgram`, `sameWitness`, `same_closed`: `OwningCall.closedModel` (so
  `OwningCall.closedShaped`) under the source model at the program of the one declaration
  `same p := let b := Nat.decEq p p; return b` with `p` borrowed, which the checker accepts with
  `Nat.decEq` imported with borrow flags: `Nat.decEq` has a class, so it needs no `OwningCall`, and
  every closed call of `same` meets `OwningCall` and returns a value that is not a heap reference,
  as the call of `Nat.decEq` does (`ModelClass.closedCall_inv`).
-/

namespace CertiLeanTest.Ownership.Call

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant CertiLean.Tactic.Ownership
open CertiLeanTest.Ownership.Invariant

/-- `primitives` whose calls return their one argument, a value that meets `ok`, and change no
state. -/
def moveLogical (primitives : Primitives) (ok : Value → Prop) : Primitives :=
  { primitives with call := fun _ values state state' result =>
      state' = state ∧ values = [result] ∧ ok result }

/-- The counted calls of `moveLogical`: the same relation without the condition on the
result. -/
def moveCounted (primitives : Primitives) : Primitives :=
  { primitives with call := fun _ values state state' result => state' = state ∧ values = [result] }

/-- A call that returns the argument it owns meets `OwningCall`: the counted state does not
change (it grows trivially), and the reference of the argument becomes the reference of the
result. -/
theorem move_owning (primitives : Primitives) (ok : Value → Prop) (function : Name)
    (values borrowed : List Value) :
    OwningCall (moveLogical primitives ok) (moveCounted primitives) function values values
      borrowed := by
  rintro logical logical' result ⟨rfl, rfl, -⟩
  exact ⟨rfl, fun _ counted hrel hbelow hchildren hcovers hlive _ _ =>
    ⟨counted, ⟨rfl, rfl⟩, ⟨counted, .refl _, Nat.le_refl _, fun _ _ => rfl⟩, hrel, hbelow,
      hcovers, hlive, hchildren⟩⟩

/-- `Tracks.check_owningCall` at `let s := g p; dec s; unreachable` from `ownedP` on `oneCell`
when `g` owns `p` and returns it. -/
theorem letCallObjMove_step (byteOrder : ByteOrder) (primitives : Primitives) :
    ∃ out state' counted',
      checkCodeWithFuel 2 (callCtx false) state'
        (.dec (uniqFVarId 2) 1 true false none (.unreach obj)) = .ok out ∧
      (moveCounted primitives).call `g [.heap 0] oneCell counted' (.heap 0) ∧
      Tracks byteOrder state' [] [] (oneCell.write (uniqFVarId 2) (.heap 0))
        (counted'.write (uniqFVarId 2) (.heap 0)) := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hsignature : signature (callCtx false) `g = some [false] := by
    with_unfolding_all rfl
  obtain ⟨state', counted', hnext, hcall, htracks, -, -⟩ :=
    Tracks.check_owningCall (primitives := moveLogical primitives (∃ address, · = .heap address))
      (primitives' := moveCounted primitives) oneCell_tracks
      (show checkCodeWithFuel 3 (callCtx false) ownedP
        (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) = .ok _ by
          with_unfolding_all rfl)
      rfl rfl rfl rfl
      (fun entry hentry => by
        rw [List.mem_singleton.mp hentry]
        decide)
      (.cons (.fvar hread) .nil)
      (fun flags owned _ hsig howned _ => by
        rw [hsignature] at hsig
        cases hsig
        simp only [callOwnedArgs, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
          List.filterMap_nil, Bool.false_eq_true, ↓reduceIte] at howned
        cases howned with
        | cons harg hnil =>
          cases hnil
          obtain rfl := Option.some.inj (harg.fvar_read.symm.trans hread)
          exact move_owning primitives _ `g _ _ _)
      ⟨rfl, rfl, 0, rfl⟩ (oneCell_present.objectsPresent.alivePresent _)
      (Backed.ownedP_backed [] oneCell oneCell) oneCell_children
  exact ⟨_, state', counted', hnext, hcall, htracks⟩

/-- The values of one variable argument are one value of the variable. -/
theorem evalArgs_singleton {rt : RuntimeModel} {state : rt.State} {x : FVarId}
    {values : List rt.Value} (h : EvalArgs rt state [.fvar x] values) :
    ∃ value, EvalArg rt state (.fvar x) value ∧ values = [value] := by
  cases h with
  | cons harg hnil =>
    cases hnil
    exact ⟨_, harg, rfl⟩

/-- `Tracks.lift_finalTree` at `let s := g p; dec s; unreachable` (`FinalTree.owningCall`) from
`ownedP` on `oneCell`, when `g` takes `p` owned (the borrow flags `signs` are those of
`callCtx false`) and returns it (`move_owning`): the checker accepts the body, which moves the
token of `p` to the callee and gives `s` the callee's result, and the logical run, in which `s`
reads `.heap 0`, lifts to a counted run that also reaches `unreachable`. -/
theorem letCallObjMoveDecUnreach_lifted (primitives : Primitives) :
    ∃ resultC,
      Exec (model (moveCounted primitives).withConcreteReferenceEffects) JoinEnv.empty oneCell
        (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) resultC ∧
      Lifted (primitives := moveLogical primitives (∃ address, · = .heap address)) []
        (.unreachable (oneCell.write (uniqFVarId 2) (.heap 0))) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hreadS : (oneCell.write (uniqFVarId 2) (.heap 0)).read (uniqFVarId 2) = some (.heap 0) := by
    simp [State.read, State.write]
  have hexec : Exec (ghostRC (model (moveLogical primitives (∃ address, · = .heap address))))
      JoinEnv.empty oneCell (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj)))
      (.unreachable (oneCell.write (uniqFVarId 2) (.heap 0))) :=
    .letStep (.fullApply (.cons (.fvar hread) .nil) ⟨rfl, rfl, 0, rfl⟩)
      (.decrement hreadS rfl .unreachable)
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (signs := signature (callCtx false))
    (fits := fun _ => [])
    (objects := fun _ => [])
    (jumping := false) (grows := false) (names := [(uniqFVarId 1).name]) (vars := [uniqFVarId 1])
    (.owningCall (flags := [false]) rfl rfl rfl (by with_unfolding_all rfl)
      (fun state values owned _ hvalues howned _ _ => ?_)
      (fun _ _ _ _ _ _ hcall => by
        obtain ⟨-, -, _, rfl⟩ := hcall
        exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
        (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_))
    (fuel := 3) (ctx := callCtx false) (jumps := fun _ _ _ => False)
    (fun h => nomatch h.1) (fun _ _ h => h) (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun h => nomatch h) hexec
    (by simp only [LetsHold, LetTyped]; simp)
    (by simp [CasesFit])
    oneCell_tracks (by with_unfolding_all rfl) (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide)) (fun x hx => ?_)
    (fun x hx => ?_) (fun h => nomatch h) (Backed.ownedP_backed [] oneCell oneCell)
    oneCell_children
  · simp only [callOwnedArgs, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
      List.filterMap_nil, Bool.false_eq_true, ↓reduceIte] at howned
    obtain ⟨value, harg, rfl⟩ := evalArgs_singleton hvalues
    obtain ⟨value', harg', rfl⟩ := evalArgs_singleton howned
    obtain rfl := Option.some.inj (harg'.fvar_read.symm.trans harg.fvar_read)
    exact move_owning primitives _ `g _ _ _
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨_, hread, trivial, fun _ h => nomatch h⟩

/-- `primitives` whose calls allocate a constructor object (`wrapInfo`, count one) whose fields
are their arguments, none of them a scalar, and return it. -/
def wrapLogical (primitives : Primitives) : Primitives :=
  { primitives with call := fun _ values state state' result =>
      (∀ value ∈ values, ∀ scalar, value ≠ .scalar scalar) ∧
        state' = (state.allocate (HeapObject.initialConstructor wrapInfo values)).1 ∧
        result = .heap state.next }

/-- The counted calls of `wrapLogical`: the same allocation. -/
def wrapCounted (primitives : Primitives) : Primitives :=
  { primitives with call := fun _ values state state' result =>
      state' = (state.allocate (HeapObject.initialConstructor wrapInfo values)).1 ∧
        result = .heap state.next }

/-- A call that wraps the arguments it owns in a new object meets `OwningCall`
(`OwningCall.allocate`): the references of the arguments move into the new object. -/
theorem wrap_owning (primitives : Primitives) (function : Name) (values borrowed : List Value) :
    OwningCall (wrapLogical primitives) (wrapCounted primitives) function values values
      borrowed := by
  intro logical logical' result hcall
  have hscalar : ∀ value ∈ values, ∀ scalar, value ≠ .scalar scalar := hcall.1
  exact OwningCall.allocate (primitives := wrapLogical primitives)
    (primitives' := wrapCounted primitives)
    (object := HeapObject.initialConstructor wrapInfo values)
    rfl rfl hscalar (fun _ _ _ h => h.2) (fun _ => ⟨rfl, rfl⟩) logical logical' result hcall

/-- `Tracks.lift_finalTree` at `let s := g p; dec s; unreachable` (`FinalTree.owningCall`) from
`ownedP` on `oneCell`, when `g` takes `p` owned and returns a new object whose field is `p`
(`wrap_owning`): the logical run, in which `s` reads the new object, lifts to a counted run that
also reaches `unreachable`. -/
theorem letCallObjWrapDecUnreach_lifted (primitives : Primitives) :
    ∃ resultC,
      Exec (model (wrapCounted primitives).withConcreteReferenceEffects) JoinEnv.empty oneCell
        (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj))) resultC ∧
      Lifted (primitives := wrapLogical primitives) []
        (.unreachable ((oneCell.allocate (HeapObject.initialConstructor wrapInfo [.heap 0])).1.write
          (uniqFVarId 2) (.heap oneCell.next))) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hreadS : ((oneCell.allocate (HeapObject.initialConstructor wrapInfo [.heap 0])).1.write
      (uniqFVarId 2) (.heap oneCell.next)).read (uniqFVarId 2) = some (.heap oneCell.next) := by
    simp [State.read, State.write]
  have hnone : ∀ value ∈ [Value.heap 0], ∀ scalar, value ≠ .scalar scalar := by
    intro value hmem scalar heq
    rw [List.mem_singleton.mp hmem] at heq
    cases heq
  have hexec : Exec (ghostRC (model (wrapLogical primitives))) JoinEnv.empty oneCell
      (letCallObj (.dec (uniqFVarId 2) 1 true false none (.unreach obj)))
      (.unreachable ((oneCell.allocate (HeapObject.initialConstructor wrapInfo [.heap 0])).1.write
        (uniqFVarId 2) (.heap oneCell.next))) :=
    .letStep (.fullApply (.cons (.fvar hread) .nil) ⟨hnone, rfl, rfl⟩)
      (.decrement hreadS rfl .unreachable)
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (signs := signature (callCtx false))
    (fits := fun _ => [])
    (objects := fun _ => [])
    (jumping := false) (grows := false) (names := [(uniqFVarId 1).name]) (vars := [uniqFVarId 1])
    (.owningCall (flags := [false]) rfl rfl rfl (by with_unfolding_all rfl)
      (fun state values owned _ hvalues howned _ _ => ?_)
      (fun _ _ _ _ _ _ hcall => by
        obtain ⟨-, -, rfl⟩ := hcall
        exact (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨trivial, fun _ h => nomatch h⟩)
        (by decide)
      (.final (.decrement (.unreach [] obj)) fun x hx => ?_))
    (fuel := 3) (ctx := callCtx false) (jumps := fun _ _ _ => False)
    (fun h => nomatch h.1) (fun _ _ h => h) (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun h => nomatch h) hexec
    (by simp only [LetsHold, LetTyped]; simp)
    (by simp [CasesFit])
    oneCell_tracks (by with_unfolding_all rfl) (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide)) (fun x hx => ?_)
    (fun x hx => ?_) (fun h => nomatch h) (Backed.ownedP_backed [] oneCell oneCell)
    oneCell_children
  · simp only [callOwnedArgs, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons,
      List.filterMap_nil, Bool.false_eq_true, ↓reduceIte] at howned
    obtain ⟨value, harg, rfl⟩ := evalArgs_singleton hvalues
    obtain ⟨value', harg', rfl⟩ := evalArgs_singleton howned
    obtain rfl := Option.some.inj (harg'.fvar_read.symm.trans harg.fvar_read)
    exact wrap_owning primitives `g _ _ _
  · rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self
  · rw [List.mem_singleton.mp hx]
    rfl
  · rw [List.mem_singleton.mp hx]
    exact ⟨_, hread, trivial, fun _ h => nomatch h⟩

/-- `Final.check_tokens` at `return p` from `ownedP`, which the checker accepts: no variable is
decremented, and the other tokens `extra`, all tokens of `ownedP` up to order, are the value
`.heap 0` of `p`, whose kind takes a token. -/
theorem oneCell_return_extra (ctx : Ownership.Ctx) :
    ∃ extra, (tokensOf oneCell ownedP).Perm extra ∧ extra.Perm [.heap 0] := by
  have hcheck : Ownership.checkCodeWithFuel 1 ctx ownedP (.return (uniqFVarId 1)) = .ok {} := rfl
  obtain ⟨pre, -, hsub, extra, hperm, hreturn⟩ :=
    (Final.return [] (uniqFVarId 1)).check_tokens oneCell oneCell_holds.nodup hcheck
      (fun _ hx => by cases hx)
  have hpre : pre = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    simpa using hsub x hx
  subst hpre
  refine ⟨extra, by simpa using hperm.symm, ?_⟩
  have h := hreturn (uniqFVarId 1) rfl
  rw [takesTokenAt, ownedP_get] at h
  simpa [takesToken, oneCell, State.read] using h

/-- `Tracks.lift_finalReturned` at `return p` from `ownedP` on `oneCell`: the logical run
returns `.heap 0`, and the counted run returns it too with `Entry` at the end for some tokens in
front of `[.heap 0]`, the token of the result. -/
theorem oneCell_return_owned (primitives primitives' : Primitives) (ctx : Ownership.Ctx) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty oneCell
        (.return (uniqFVarId 1)) resultC ∧
      Lifted (primitives := primitives) [.heap 0] (.returned (.heap 0) oneCell) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell (.return (uniqFVarId 1))
      (.returned (.heap 0) oneCell) := .return hread
  have hcheck : Ownership.checkCodeWithFuel 1 ctx ownedP (.return (uniqFVarId 1)) = .ok {} := rfl
  exact Tracks.lift_finalReturned (primitives' := primitives') (.return [] _) hexec
    (oneCell_tracks (byteOrder := .little))
    hcheck (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx)
    oneCell_children

/-- `Tracks.enter` for a callee with the one owned parameter `ownedParam` called with `.heap 0`
from `oneCell`, in which the caller holds the token of `.heap 0` (`oneCell_holds`) and keeps no
other token: the fresh counted frame binds `p` as well, and `Tracks` holds for the callee's entry
state `paramState [ownedParam]` with no frame and no reuse cells. -/
theorem oneCell_tracks_enter (primitives primitives' : Primitives) :
    ∃ countedBound, CertiLean.bindParams (model primitives') [ownedParam] [.heap 0]
        (Model.enter oneCell) = some countedBound ∧
      Tracks .little (paramState [ownedParam]) [] []
        ((Model.enter oneCell).write ownedParam.fvarId (.heap 0)) countedBound := by
  have htokens : tokensOf oneCell ownedP ++ [] =
      boundTokens ([ownedParam].map paramVar) [.heap 0] ++ [] := rfl
  refine Tracks.enter (primitives := primitives) (htokens ▸ oneCell_holds.entry) (by simp) rfl ?_
  intro param value hmem hnone
  cases hmem with
  | head => exact absurd hnone (by decide)
  | tail _ hmem => cases hmem

/-- `Tracks.enter_present` at the call of `oneCell_tracks_enter`: the counted entry state also has
its objects' fields and children present. -/
theorem oneCell_tracks_enter_present (primitives primitives' : Primitives) :
    ∃ countedBound, CertiLean.bindParams (model primitives') [ownedParam] [.heap 0]
        (Model.enter oneCell) = some countedBound ∧
      Tracks .little (paramState [ownedParam]) [] []
        ((Model.enter oneCell).write ownedParam.fvarId (.heap 0)) countedBound ∧
      ObjectsPresent countedBound ∧ ChildrenPresent countedBound := by
  have htokens : tokensOf oneCell ownedP ++ [] =
      boundTokens ([ownedParam].map paramVar) [.heap 0] ++ [] := rfl
  refine Tracks.enter_present (primitives := primitives) (htokens ▸ oneCell_holds.entry)
    (by simp) rfl ?_ oneCell_present.objectsPresent oneCell_children ?_
  · intro param value hmem hnone
    cases hmem with
    | head => exact absurd hnone (by decide)
    | tail _ hmem => cases hmem
  · intro value hmem address hvalue
    cases hmem with
    | head => cases hvalue; rfl
    | tail _ hmem => cases hmem

/-- `ObjectsPresent.leave`: back in `oneCell` from a callee that ended in `oneCell`, the objects
of the caller's locals are present. -/
theorem oneCell_objectsPresent_leave : ObjectsPresent (Model.leave oneCell oneCell) :=
  oneCell_present.objectsPresent.leave oneCell_present.objectsPresent.locals

/-- `ObjectsPresent.alivePresent`: in `oneCell` the objects of the locals that the checker state
`paramState [ownedParam]` lets the code use are present. -/
theorem oneCell_alivePresent : AlivePresent (paramState [ownedParam]) oneCell :=
  oneCell_present.objectsPresent.alivePresent _

/-- `State.Grows.trans` from `oneCell`, whose one object lies below `next` (one example of its
premise). -/
theorem oneCell_grows_trans : oneCell.Grows oneCell :=
  State.Grows.trans oneCell_holds.entry.below (.refl _) (.refl _)

/-- `State.Grows.leave` for a callee entered at `oneCell.write p (.heap 0)` (the heap and `next`
of `oneCell`) that changes nothing: back in `oneCell` the state grew. -/
theorem oneCell_grows_leave :
    oneCell.Grows (Model.leave oneCell (oneCell.write (uniqFVarId 1) (.heap 0))) :=
  State.Grows.leave rfl rfl (.refl _)

/-- `Entry.dropFront`: dropping the one token of `oneCell` (`oneCell_holds`) leaves `Entry` with
no token. -/
theorem oneCell_entry_dropFront : Entry [] oneCell oneCell :=
  Entry.dropFront oneCell_holds.entry

/-- `boundTokens_paramVar_sublist` and `Entry.of_sublist` at the one owned parameter `ownedParam`
called with `.heap 0` from `oneCell`: the caller's `Entry` for the owned values gives the `Entry`
of `Tracks.enter`. -/
theorem ownedParam_tokens :
    Entry (boundTokens ([ownedParam].map paramVar) [.heap 0] ++ []) oneCell oneCell :=
  oneCell_holds.entry.of_sublist
    ((boundTokens_paramVar_sublist [ownedParam] [.heap 0]).append_right [])

/-- `ObjectsPresent.enter`: the objects of `oneCell` stay present at a callee's entry. -/
theorem oneCell_objectsPresent_enter : ObjectsPresent (Model.enter oneCell) :=
  oneCell_present.objectsPresent.enter

/-- `OwningStep.closedCall` for the calls of `moveLogical` closed over no declarations, with every
condition `ok` on their results, at every precondition `pre` on the arguments: every closed call
at values that meet `pre` meets `OwningCall` (an instance of both premises; a list with bodies
needs the lift of the bodies). -/
theorem move_closed (primitives : Primitives) (ok : Value → Prop)
    (pre : Name → List Value → Prop) (function : Name) (values : List Value)
    (hpre : pre function values) :
    OwningCall { moveLogical primitives ok with
        call := closedCall (rt := ghostRC (model (moveLogical primitives ok))) []
          (moveLogical primitives ok).call Model.enter Model.leave }
      (moveCounted primitives) function values values [] := fun _ _ _ hcall =>
  (OwningStep.closedCall (owned := fun _ values => values) (borrowed := fun _ _ => [])
    (Q := fun _ _ _ _ _ => True) (inv := fun _ _ _ => True)
    (fun function values _ => move_owning primitives ok function values [])
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ hd => by simp at hd) function values hpre).1
    _ _ _ ⟨trivial, hcall⟩

/-- `OwningStep.closedCall` at every condition `inv` on the calls (of the function, the values
and the caller state): the closed calls of `moveLogical` over no declarations that meet `inv` meet
`OwningCall`. -/
example (primitives : Primitives) (ok : Value → Prop)
    (inv : Name → List Value → Runtime.State → Prop)
    (function : Name) (values : List Value) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => inv function values state ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) []
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (moveCounted primitives) function values values [] :=
  (OwningStep.closedCall (owned := fun _ values => values) (borrowed := fun _ _ => [])
    (Q := fun _ _ _ _ _ => True) (pre := fun _ _ => True) (inv := inv)
    (fun function values _ => move_owning primitives ok function values [])
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ hd => by simp at hd) function values trivial).1

/-- `move_closed` at the precondition that a call has one argument, at the argument `.heap 0`. -/
example (primitives : Primitives) (ok : Value → Prop) (function : Name) :
    OwningCall { moveLogical primitives ok with
        call := closedCall (rt := ghostRC (model (moveLogical primitives ok))) []
          (moveLogical primitives ok).call Model.enter Model.leave }
      (moveCounted primitives) function [.heap 0] [.heap 0] [] :=
  move_closed primitives ok (fun _ values => values.length = 1) function [.heap 0] rfl

/-- `OwningStep.ofTree` at a callee with the one owned parameter `ownedParam` and the body
`return p` (a `FinalTree` leaf without field sets), called with every value `value` (an object,
a scalar or a tagged value) from every logical state, with the counted calls of `moveCounted`
(which return their one argument and change no state): `OwningStep` with the owned argument
`value` and no borrowed one. -/
theorem identity_owningStep (primitives : Primitives) (ctx : Ownership.Ctx)
    (logical : Runtime.State) (value : Value) :
    OwningStep (moveCounted primitives) `identity [value] [value] [] logical
      (Model.leave logical ((Model.enter logical).write ownedParam.fvarId value)) value := by
  have hread : ((Model.enter logical).write ownedParam.fvarId value).read ownedParam.fvarId =
      some value := by
    simp [State.read, State.write]
  have hcheck : Ownership.checkCodeWithFuel 1 ctx (paramState [ownedParam])
      (.return ownedParam.fvarId) = .ok {} := rfl
  refine OwningStep.ofTree (primitives := primitives) (signs := fun _ => none)
    (names := [ownedParam.fvarId.name]) (vars := []) (params := [ownedParam])
    (body := .return ownedParam.fvarId) (jumps := fun _ _ _ => False)
    (.final (.return [] _) fun _ hx => by cases hx) .return (fun _ _ h => nomatch h) hcheck
    (by simp [paramState]) (fun _ hx => by cases hx) (fun _ hx => by cases hx)
    (by simp [LetsHold]) (by simp [CasesFit]) (.return hread) (by simp) rfl ?_ ?_
  · intro param value hmem hnone
    cases hmem with
    | head => exact absurd hnone (by decide)
    | tail _ hmem => cases hmem
  · intro counted countedEntry countedFinal hbindC hrun
    obtain ⟨hheapE, hnextE⟩ := State.heap_next_of_bindParams hbindC
    obtain ⟨_, -, hresult⟩ := (Exec.return_iff _ _ _ _ _).mp hrun
    injection hresult with _ hstate
    rw [hstate]
    refine And.intro ?_ rfl
    cases counted
    cases countedEntry
    simp only [Model.enter] at hheapE hnextE
    subst hheapE hnextE
    rfl

/-- `let s : ty := g p; return s`, binding the variable `s` that `uniqFVarId 2` names to a call of
`g` on `p` (`uniqFVarId 1`) at the type `ty`, and returning it. -/
def forwardBody (ty : Expr) : Code .impure :=
  let value : LetValue .impure := .fap `g #[.fvar (uniqFVarId 1)]
  .let { fvarId := uniqFVarId 2, binderName := `s, type := ty, value } (.return (uniqFVarId 2))

/-- The declaration `forward p := let s := g p; return s` (`forwardBody ty`) at the type `ty`,
with the one owned parameter `ownedParam` (`p`). -/
def forwardDecl (ty : Expr) : Decl .impure where
  toSignature := { name := `forward, levelParams := [], type := ty, params := #[ownedParam] }
  value := .code (forwardBody ty)
  recursive := false
  inlineAttr? := none

/-- `OwningCall.closedShaped` at the program `[forwardDecl ty]` at the type `ty`, `obj`, `tobj` or
`UInt8`, which the checker accepts (`Ownership.check`, by `decide`) with the witness that the one
parameter of the primitive `g` is owned and whose body `finalShape` accepts (by `decide`), over the
calls of `moveLogical` that return the one argument they own, a value that meets the condition `ok`,
under which every result is, at a reference type, an object (`Value.IsObject`), a tagged value only
at `tobj`, and at `UInt8` no heap reference (`g` is then `scalar` in `finalShape`): every closed
call of the program meets `OwningCall` against the counted calls of `moveCounted` closed over the
program, with the first argument owned and no borrowed one, and returns a value that meets `ok` (the
condition `Q` of `OwningCall.closedShaped`, at the precondition `pre := fun _ _ => True`). The
body's tree is `FinalTree.ofShape`; each body run under calls that meet `OwningStep` and `ok`
returns the result of the call of `g`. -/
theorem forward_closed (primitives : Primitives) {ty : Expr}
    (hty : ty = obj ∨ ty = tobj ∨ ty = .const ``UInt8 []) {ok : Value → Prop}
    (hok : ∀ result, ok result →
      if (refType ty).isSome then
        result.IsObject ∧ ∀ payload, result = .tagged payload → refType ty = some false
      else ∀ address, result ≠ .heap address)
    (function : Name) (values : List Value) :
    OwningCall { moveLogical primitives ok with
        call := closedCall (rt := ghostRC (model (moveLogical primitives ok))) [forwardDecl ty]
          (moveLogical primitives ok).call Model.enter Model.leave }
      (closedCounted [forwardDecl ty] (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        [forwardDecl ty] (moveLogical primitives ok).call Model.enter Model.leave function values
        state state' result →
      ok result := by
  have hflags : ∀ function flags, signature
      { program := { decls := [forwardDecl ty], prims := [] },
        witness := { imports := [(`g, [false])] }, entries := [] } function = some flags →
      flags = [false] := by
    intro function flags hsign
    cases hname : (forwardDecl ty).name == function <;>
      simp only [signature, List.find?, hname] at hsign
    · simp only [List.lookup] at hsign
      split at hsign
      · exact (Option.some.inj hsign).symm
      · cases hsign
    · exact (Option.some.inj hsign).symm
  refine (OwningCall.closedShaped (inv := fun _ _ _ => True) (fits := fun _ => []) (checked := [])
    (P := { decls := [forwardDecl ty], prims := [] })
    (W := { imports := [(`g, [false])] }) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => !(refType ty).isSome)
    (tagged := fun _ => refType ty == some false)
    (lets := fun _ => false) (calls := fun _ => none) (pending := fun _ => [])
    (Q := fun _ _ _ _ result => ok result) (pre := fun _ _ => True) ?_ (by simp [Program.names])
    ?_ ?_ (fun _ _ _ h => (nomatch h)) (fun _ h => (nomatch h)) (fun _ _ => rfl)
    (fun _ _ h => nomatch h) ?_ (fun _ _ _ _ _ _ hcall => hcall.2.2)
    ?_ ?_ ?_ ?_ function values trivial).imp (fun h _ _ _ hcall => h _ _ _ ⟨trivial, hcall⟩)
    fun h _ _ _ hcall => h _ _ _ trivial hcall
  · rcases hty with rfl | rfl | rfl <;> decide
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    simp [forwardDecl]
  · intro d hd body hval
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    rcases hty with rfl | rfl | rfl <;> decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ _ _ result h
    have hres := hok result h
    cases htype : (refType ty).isSome
    · rw [ite_eq_right (by simp [htype])] at hres
      exact (ite_eq_left (by simp)).mpr hres
    · rw [ite_eq_left htype] at hres
      obtain ⟨hobject, htagged⟩ := hres
      exact (ite_eq_right (by simp)).mpr
        ⟨hobject, fun payload hpayload => by simpa using htagged payload hpayload⟩
  · intro R _ hR d hd body hval values _ state bound result final _ hbind hexec
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    obtain ⟨state', value, hvalue, hnext⟩ :=
      (Exec.let_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _ _).mp
        hexec
    obtain ⟨_, -, hcall⟩ :=
      evalLet_fap_inv (rt := withCall (ghostRC (model (moveLogical primitives ok))) R) hvalue
    obtain ⟨value', hread, hresult⟩ :=
      (Exec.return_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _).mp
        hnext
    have hres : result = value := by
      injection hresult with h
      rw [h]
      exact (Option.some.inj
        (by simpa [Source.withCall, ghostRC, model, State.read, State.write] using hread)).symm
    refine ⟨R, fun _ _ _ => False, fun _ _ _ _ _ h => ⟨h, fun _ _ _ _ => ⟨trivial, trivial⟩⟩, hexec,
      fun _ h => (nomatch h), by simp [forwardBody, CasesFit], ?_,
      hres ▸ (hR _ _ _ _ _ hcall trivial trivial).2⟩
    intro param value hmem hnone
    cases values with
    | nil => cases hmem
    | cons v rest =>
      simp only [forwardDecl, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
        Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact absurd hnone (by decide)

/-- `OwningCall.closedLeaf` at the program `[forwardDecl ty]` of `forward_closed`, at the
precondition `pre := fun _ _ => True` and arguments that fit the parameter's type when the function
is `forward`: the body run need show neither the pending objects nor the scalar parameters, and
as the body applies only `g`, which is no declaration, its run is one under the calls of `g`
(`exec_restrict`) and need not be rebuilt. -/
theorem forward_typed (primitives : Primitives) {ty : Expr}
    (hty : ty = obj ∨ ty = tobj ∨ ty = .const ``UInt8 []) {ok : Value → Prop}
    (hok : ∀ result, ok result →
      if (refType ty).isSome then
        result.IsObject ∧ ∀ payload, result = .tagged payload → refType ty = some false
      else ∀ address, result ≠ .heap address)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl ty], d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { moveLogical primitives ok with
        call := closedCall (rt := ghostRC (model (moveLogical primitives ok))) [forwardDecl ty]
          (moveLogical primitives ok).call Model.enter Model.leave }
      (closedCounted [forwardDecl ty] (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        [forwardDecl ty] (moveLogical primitives ok).call Model.enter Model.leave function values
        state state' result →
      ok result := by
  have hflags : ∀ function flags, signature
      { program := { decls := [forwardDecl ty], prims := [] },
        witness := { imports := [(`g, [false])] }, entries := [] } function = some flags →
      flags = [false] := by
    intro function flags hsign
    cases hname : (forwardDecl ty).name == function <;>
      simp only [signature, List.find?, hname] at hsign
    · simp only [List.lookup] at hsign
      split at hsign
      · exact (Option.some.inj hsign).symm
      · cases hsign
    · exact (Option.some.inj hsign).symm
  refine OwningCall.closedLeaf (P := { decls := [forwardDecl ty], prims := [] })
    (W := { imports := [(`g, [false])] }) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => !(refType ty).isSome)
    (tagged := fun _ => refType ty == some false)
    (lets := fun _ => false) (calls := fun _ => none) (pending := fun _ => [])
    (Q := fun _ _ _ _ result => ok result) (pre := fun _ _ => True) ?_
    (fun _ _ _ _ _ _ => trivial) ?_ (by simp [Program.names])
    ?_ ?_ (fun _ _ _ h => (nomatch h)) (fun _ h => (nomatch h)) (fun _ _ => rfl)
    (fun _ _ h => nomatch h) ?_ (fun _ _ _ _ _ _ hcall => hcall.2.2)
    ?_ ?_ ?_ ?_ function values trivial htyped
  · intro d hd body hval
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    simp [forwardBody, forwardDecl, LetsHold]
  · rcases hty with rfl | rfl | rfl <;> decide
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    simp [forwardDecl]
  · intro d hd body hval
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    rcases hty with rfl | rfl | rfl <;> decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ _ _ result h
    have hres := hok result h
    cases htype : (refType ty).isSome
    · rw [ite_eq_right (by simp [htype])] at hres
      exact (ite_eq_left (by simp)).mpr hres
    · rw [ite_eq_left htype] at hres
      obtain ⟨hobject, htagged⟩ := hres
      exact (ite_eq_right (by simp)).mpr
        ⟨hobject, fun payload hpayload => by simpa using htagged payload hpayload⟩
  · intro R _ hR d hd body hval values _ _ state bound result final hbind hexec
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    obtain ⟨state', value, hvalue, hnext⟩ :=
      (Exec.let_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _ _).mp
        hexec
    obtain ⟨_, _, hcall⟩ :=
      evalLet_fap_inv (rt := withCall (ghostRC (model (moveLogical primitives ok))) R) hvalue
    obtain ⟨value', hread, hresult⟩ :=
      (Exec.return_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _).mp
        hnext
    have hres : result = value := by
      injection hresult with h
      rw [h]
      exact (Option.some.inj
        (by simpa [Source.withCall, ghostRC, model, State.read, State.write] using hread)).symm
    have hnot : ∀ d ∈ [forwardDecl ty], d.name ≠ `g := by simp [forwardDecl]
    exact ⟨fun _ _ _ => False, by simp [forwardBody, CasesFit],
      hres ▸ (hR _ _ _ _ _ hcall trivial fun d hd hname => absurd hname (hnot d hd)).2⟩

/-- `OwningCall.closedTyped` at the same program, statement and premises as `forward_typed`, with
the body run restricted by `exec_restrictFit`: it shows where it calls (`CallsMeet`: only `g`,
which is no declaration) instead of being rebuilt under other calls. -/
example (primitives : Primitives) {ty : Expr}
    (hty : ty = obj ∨ ty = tobj ∨ ty = .const ``UInt8 []) {ok : Value → Prop}
    (hok : ∀ result, ok result →
      if (refType ty).isSome then
        result.IsObject ∧ ∀ payload, result = .tagged payload → refType ty = some false
      else ∀ address, result ≠ .heap address)
    (function : Name) (values : List Value)
    (htyped : ∀ d ∈ [forwardDecl ty], d.name = function → ArgsTyped d.params.toList values) :
    OwningCall { moveLogical primitives ok with
        call := closedCall (rt := ghostRC (model (moveLogical primitives ok))) [forwardDecl ty]
          (moveLogical primitives ok).call Model.enter Model.leave }
      (closedCounted [forwardDecl ty] (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, closedCall (rt := ghostRC (model (moveLogical primitives ok)))
        [forwardDecl ty] (moveLogical primitives ok).call Model.enter Model.leave function values
        state state' result →
      ok result := by
  have hflags : ∀ function flags, signature
      { program := { decls := [forwardDecl ty], prims := [] },
        witness := { imports := [(`g, [false])] }, entries := [] } function = some flags →
      flags = [false] := by
    intro function flags hsign
    cases hname : (forwardDecl ty).name == function <;>
      simp only [signature, List.find?, hname] at hsign
    · simp only [List.lookup] at hsign
      split at hsign
      · exact (Option.some.inj hsign).symm
      · cases hsign
    · exact (Option.some.inj hsign).symm
  refine (OwningCall.closedTyped (inv := fun _ _ _ => True) (fits := fun _ => []) (checked := [])
    (P := { decls := [forwardDecl ty], prims := [] })
    (W := { imports := [(`g, [false])] }) (primitives := moveLogical primitives ok)
    (primitives' := moveCounted primitives) (owned := fun _ values => values.take 1)
    (borrowed := fun _ _ => []) (scalar := fun _ => !(refType ty).isSome)
    (tagged := fun _ => refType ty == some false)
    (lets := fun _ => false) (calls := fun _ => none) (pending := fun _ => [])
    (Q := fun _ _ _ _ result => ok result) (pre := fun _ _ => True) ?_
    (by simp [Program.names])
    ?_ ?_ (fun _ _ _ h => (nomatch h)) (fun _ h => (nomatch h)) (fun _ _ => rfl)
    (fun _ _ h => nomatch h) ?_ (fun _ _ _ _ _ _ hcall => hcall.2.2)
    ?_ ?_ ?_ ?_ function values trivial htyped).imp
    (fun h _ _ _ hcall => h _ _ _ ⟨trivial, hcall⟩) fun h _ _ _ hcall => h _ _ _ trivial hcall
  · rcases hty with rfl | rfl | rfl <;> decide
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    simp [forwardDecl]
  · intro d hd body hval
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    rcases hty with rfl | rfl | rfl <;> decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := hflags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ _ _ result h
    have hres := hok result h
    cases htype : (refType ty).isSome
    · rw [ite_eq_right (by simp [htype])] at hres
      exact (ite_eq_left (by simp)).mpr hres
    · rw [ite_eq_left htype] at hres
      obtain ⟨hobject, htagged⟩ := hres
      exact (ite_eq_right (by simp)).mpr
        ⟨hobject, fun payload hpayload => by simpa using htagged payload hpayload⟩
  · intro R _ hR d hd body hval values _ _ state bound result final _ hbind hexec
    rw [List.mem_singleton] at hd
    subst hd
    obtain rfl : body = forwardBody ty := by
      injection hval with h
      exact h.symm
    obtain ⟨state', value, hvalue, hnext⟩ :=
      (Exec.let_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _ _).mp
        hexec
    obtain ⟨_, _, hcall⟩ :=
      evalLet_fap_inv (rt := withCall (ghostRC (model (moveLogical primitives ok))) R) hvalue
    obtain ⟨value', hread, hresult⟩ :=
      (Exec.return_iff (withCall (ghostRC (model (moveLogical primitives ok))) R) _ _ _ _).mp
        hnext
    have hres : result = value := by
      injection hresult with h
      rw [h]
      exact (Option.some.inj
        (by simpa [Source.withCall, ghostRC, model, State.read, State.write] using hread)).symm
    have hnot : ∀ d ∈ [forwardDecl ty], d.name ≠ `g := by simp [forwardDecl]
    have hmeet : CallsMeet (withCall (ghostRC (model (moveLogical primitives ok))) R)
        (fun function _ _ => function = `g) bound (forwardBody ty) := by
      simp only [forwardBody, CallsMeet]
      refine ⟨fun f args hf _ _ => ?_, fun _ _ _ => trivial⟩
      injection hf with hf
      exact hf.symm
    obtain ⟨c, hc, hexec', hfit⟩ := exec_restrictFit (fit := AltValue)
      (jumps := fun _ _ _ => False) hexec hmeet (by simp [forwardBody, CasesFit])
    exact ⟨c, fun _ _ _ => False, fun _ _ _ _ _ h => ⟨(hc _ _ _ _ _ h).1, fun _ _ _ _ =>
        ⟨trivial, fun d hd hname => absurd (hname.trans (hc _ _ _ _ _ h).2) (hnot d hd),
          trivial⟩⟩,
      hexec', hfit,
      hres ▸ (hR _ _ _ _ _ hcall trivial (fun d hd hname => absurd hname (hnot d hd)) trivial).2⟩

/-- `CallsMeet.mono`: the body of `forwardDecl` applies only `g`, so it applies only functions
that are no declaration of the program. -/
example (rt : RuntimeModel) (state : rt.State) (ty : Expr)
    (h : CallsMeet rt (fun f _ _ => f = `g) state (forwardBody ty)) :
    CallsMeet rt (fun f _ _ => ∀ d ∈ [forwardDecl ty], d.name ≠ f) state (forwardBody ty) :=
  CallsMeet.mono (fun f _ _ hf d hd => by
    subst hf
    rw [List.mem_singleton] at hd
    subst hd
    simp [forwardDecl]) _ h

/-- `ArgsTyped.ofEvalArgs` at the call `g p` of `forwardBody`: the value of `p` fits the type of
`ownedParam` when every value that `p` reads does. -/
example (primitives : Primitives) (state : Runtime.State) (values : List Value)
    (hread : ∀ value, (ghostRC (model primitives)).read state (uniqFVarId 1) = some value →
      match refType ownedParam.type with
      | none => ∀ address, value ≠ .heap address
      | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false)
    (hev : EvalArgs (ghostRC (model primitives)) state [.fvar (uniqFVarId 1)] values) :
    ArgsTyped [ownedParam] values :=
  ArgsTyped.ofEvalArgs rfl (fun param arg hmem value hv => by
    obtain ⟨rfl, rfl⟩ : param = ownedParam ∧ arg = .fvar (uniqFVarId 1) := by simpa using hmem
    exact hread value hv.fvar_read) hev

/-- `ArgsTyped.vars`, `VarsTyped.evalArg` and `ArgsTyped.ofEvalArgs`: a body that passes its
parameter on to a parameter of the same type passes a value that fits that type. -/
example (primitives : Primitives) (param : Param .impure) (values values' : List Value)
    (state bound : Runtime.State) (h : ArgsTyped [param] values)
    (hbind : bindParams (ghostRC (model primitives)) [param] values state = some bound)
    (hev : EvalArgs (ghostRC (model primitives)) bound [.fvar param.fvarId] values') :
    ArgsTyped [param] values' :=
  ArgsTyped.ofEvalArgs rfl (fun p arg hmem _ hv => by
    obtain ⟨rfl, rfl⟩ : p = param ∧ arg = .fvar param.fvarId := by simpa using hmem
    exact (h.vars (by simp) hbind).evalArg (ty := p.type) (by simp) (by simp [kindFits]) hv) hev

/-- `ArgsTyped.vars` and `VarsTyped.write`: after a `let x := …` at a value that fits its type
`ty`, a body's parameter and `x` are typed variables. -/
example (primitives : Primitives) (param : Param .impure) (values : List Value)
    (state bound : Runtime.State) (x : FVarId) (ty : Expr) (value : Value)
    (h : ArgsTyped [param] values)
    (hbind : bindParams (ghostRC (model primitives)) [param] values state = some bound)
    (hx : param.fvarId.name ≠ x.name)
    (hv : match refType ty with
      | none => ∀ address, value ≠ .heap address
      | some definite => value.IsObject ∧ ∀ payload, value = .tagged payload → definite = false) :
    VarsTyped [(x, ty), (param.fvarId, param.type)] (bound.write x value) :=
  (h.vars (by simp) hbind).write (fun y ty' hmem => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact hx) hv

/-- `VarsTyped.ofLocals`: the allocation of a constructor object keeps the typed variables. -/
example (state : Runtime.State) (vars : List (FVarId × Expr)) (h : VarsTyped vars state)
    (info : Lean.Compiler.LCNF.CtorInfo) (fields : List Value) :
    VarsTyped vars (state.allocateConstructor info fields).1 :=
  h.ofLocals rfl

/-- `VarsTyped.constructorAllocation`: after `let x := ctor …` at the type `tobj`, a body's
parameter and `x` are typed variables. -/
example (state : Runtime.State) (param : Param .impure) (x : FVarId)
    (info : Lean.Compiler.LCNF.CtorInfo) (fields : List Value)
    (h : VarsTyped [(param.fvarId, param.type)] state) (hx : param.fvarId.name ≠ x.name) :
    VarsTyped [(x, .const `tobj []), (param.fvarId, param.type)]
      ((state.constructorAllocation info fields).1.write x
        (state.constructorAllocation info fields).2) :=
  h.constructorAllocation (fun y ty' hmem => by
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact hx) rfl (fun _ => rfl)

/-- `argsKind_typed` at the call `g p` of `forwardBody`: `argsKind` accepts it (`decide`), so the
value of `p` fits the type of `ownedParam` where `p` is a typed variable at that type. -/
example (primitives : Primitives) (state : Runtime.State) (values : List Value)
    (h : VarsTyped [(uniqFVarId 1, ownedParam.type)] state)
    (hev : EvalArgs (ghostRC (model primitives)) state [.fvar (uniqFVarId 1)] values) :
    ArgsTyped [ownedParam] values :=
  argsKind_typed h (by decide) hev

/-- The borrow flags `[false]` at every function are those of the parameters of the program
`[forwardDecl ty]`, the premise of `declArgs_ofFlags`. -/
theorem forward_flags (ty : Expr) :
    ∀ d ∈ [forwardDecl ty], (fun _ => [false]) d.name = d.params.toList.map (·.borrow) := by
  intro d hd
  rw [List.mem_singleton] at hd
  subst hd
  rfl

/-- `declArgs_ofFlags` at `forward_flags`: the premise `hdecl` of `OwningCall.closedChecked` at
the program `[forwardDecl ty]` with the arguments picked by the flags `[false]`. -/
example (ty : Expr) : ∀ d ∈ [forwardDecl ty], ∀ values : List Value,
    ((([false] : List Bool).zip values).filterMap fun entry =>
        if entry.1 then none else some entry.2) =
      ((d.params.toList.map (·.borrow)).zip values).filterMap
        (fun entry => if entry.1 then none else some entry.2) ∧
    ((([false] : List Bool).zip values).filterMap fun entry =>
        if entry.1 then some entry.2 else none) =
      (d.params.toList.zip values).filterMap
        (fun entry => if entry.1.borrow then some entry.2 else none) :=
  declArgs_ofFlags (flagsOf := fun _ => [false]) (forward_flags ty)

/-- `forward_closed` at `obj` over calls that return heap references: every closed call of
`[forwardDecl obj]` returns a heap reference. -/
example (primitives : Primitives) (function : Name) (values : List Value) :=
  forward_closed primitives (ty := obj) (ok := (∃ address, · = .heap address)) (.inl rfl)
    (fun _ ⟨_, h⟩ => (ite_eq_left (by with_unfolding_all rfl)).mpr
      (h ▸ ⟨trivial, fun _ h => nomatch h⟩)) function values

/-- `forward_closed` at `tobj` over calls that return any object, a heap reference or a tagged
value (a boxed scalar): every closed call of `[forwardDecl tobj]` returns an object, and the
callee `g` may return a tagged value at `tobj`. -/
example (primitives : Primitives) (function : Name) (values : List Value) :=
  forward_closed primitives (ty := tobj) (ok := Value.IsObject) (.inr (.inl rfl))
    (fun _ h => (ite_eq_left (by with_unfolding_all rfl)).mpr ⟨h, fun _ _ => rfl⟩) function values

/-- `forward_closed` at `UInt8`, a type that is not a reference, over calls that return values
that are not heap references: every closed call of `[forwardDecl UInt8]`, whose body binds an
owning call at `UInt8`, returns a value that is not a heap reference. -/
example (primitives : Primitives) (function : Name) (values : List Value) :=
  forward_closed primitives (ty := .const ``UInt8 []) (ok := fun result => ∀ address,
      result ≠ .heap address) (.inr (.inr rfl))
    (fun _ h => (ite_eq_right (by with_unfolding_all decide)).mpr h) function values

/-- `forward_typed` at `obj` over calls that return heap references, at `forward` and one heap
reference, which fits the parameter's type (`ArgsTyped`). -/
example (primitives : Primitives) (address : Address) :=
  forward_typed primitives (ty := obj) (ok := (∃ address, · = .heap address)) (.inl rfl)
    (fun _ ⟨_, h⟩ => (ite_eq_left (by with_unfolding_all rfl)).mpr
      (h ▸ ⟨trivial, fun _ h => nomatch h⟩)) `forward [.heap address] fun d hd _ => by
    rw [List.mem_singleton] at hd
    subst hd
    refine ⟨rfl, fun param value hmem => ?_⟩
    simp only [forwardDecl, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
      Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨trivial, fun _ h => nomatch h⟩

/-- The primitives `primitives` with the concrete literals of `RuntimeLimits.lean64`, the
concrete boxing and the concrete partial application of `globals`. -/
def concretePrimitives (primitives : Primitives) (globals : GlobalInfo) : Primitives :=
  ((primitives.withConcreteLiteral .lean64).withConcreteBoxing).withPartialApply globals

/-- `LetPremise.ofConcrete` at `concretePrimitives` with the calls `call` and `call'`: every value
that `concreteLet` accepts meets `LetPremise`, the premise `hlets` of `FinalTree.ofShape`, also
over calls such as those of `moveLogical` and `moveCounted`. -/
theorem concrete_lets (primitives : Primitives) (globals : GlobalInfo)
    (call call' : Name → List Value → Runtime.State → Runtime.State → Value → Prop)
    (value : LetValue .impure) (h : concreteLet .lean64 value = true) :
    LetPremise { concretePrimitives primitives globals with call }
      { concretePrimitives primitives globals with call := call' } value :=
  LetPremise.ofConcrete (primitives := { concretePrimitives primitives globals with call })
    (primitives' := { concretePrimitives primitives globals with call := call' })
    (globals := globals) (fun _ _ _ _ h => h) rfl
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ rfl h

/-- `let n : UInt8 := 5; let f : obj := pap g #[p]; let b : obj := box n; dec f; return b`: the
literal `5`, the partial application of `g` to `p` (`uniqFVarId 1`), the box of `n`, the `dec` of
the closure `f` and the return of the box. -/
def literalBoxBody : Code .impure :=
  .let
    { fvarId := uniqFVarId 2, binderName := `n, type := .const `UInt8 [],
      value := .lit (.uint8 5) } <|
    .let
      { fvarId := uniqFVarId 3, binderName := `f, type := obj,
        value := .pap `g #[.fvar (uniqFVarId 1)] } <|
      .let
        { fvarId := uniqFVarId 4, binderName := `b, type := obj,
          value := .box (.const `UInt8 []) (uniqFVarId 2) } <|
        .dec (uniqFVarId 3) 1 true false none (.return (uniqFVarId 4))

/-- `FinalTree.ofShape` at `literalBoxBody` from the variable `p`, which `finalShape` accepts
with `concreteLet` (by `decide`), over the calls of `moveLogical` on `concretePrimitives` that
return objects: `literalBoxBody` is a `FinalTree` whose literal, partial application and box meet
their premises by `concrete_lets`. -/
example (primitives : Primitives) (globals : GlobalInfo) :
    FinalTree (moveLogical (concretePrimitives primitives globals) Value.IsObject)
      (moveCounted (concretePrimitives primitives globals)) (fun _ => none) (fun _ => []) false
      [(uniqFVarId 1).name] [uniqFVarId 1] literalBoxBody :=
  FinalTree.ofShape
    (primitives := moveLogical (concretePrimitives primitives globals) Value.IsObject)
    (signs := fun _ => none) (scalar := fun _ => false) (tagged := fun _ => true)
    (lets := concreteLet .lean64) (calls := fun _ => none) (fuel := 5) (fresh := [])
    (fun _ _ h => nomatch h)
    (fun _ _ h => nomatch h)
    (concrete_lets primitives globals _ _) (fun _ _ h => nomatch h) (by decide)

/-- `let n : UInt8 := 5; let u : USize := 7; let s : obj := S; uset s[0] := u;
sset s[1, 0] : UInt8 := n; return s`, with `S` the constructor `slotInfo` of an object with one
`USize` field and one scalar byte: field sets into the object that the body allocates. -/
def slotSetBody : Code .impure :=
  .let
    { fvarId := uniqFVarId 2, binderName := `n, type := .const `UInt8 [],
      value := .lit (.uint8 5) } <|
    .let
      { fvarId := uniqFVarId 4, binderName := `u, type := .const `USize [],
        value := .lit (.usize 7) } <|
      .let { fvarId := uniqFVarId 3, binderName := `s, type := obj, value := .ctor slotInfo #[] } <|
        .uset (uniqFVarId 3) 0 (uniqFVarId 4) <|
          .sset (uniqFVarId 3) 1 0 (uniqFVarId 2) (.const `UInt8 []) (.return (uniqFVarId 3))

/-- `FinalTree.ofShape` at `slotSetBody` from the variable `p`, which `finalShape` accepts from no
fresh variable with `concreteLet` (by `decide`): the `let` of `S` makes `s` fresh (`freshAfter`),
the byte order premise of the `sset` is `concrete_lets` at the scalar projection of its slot, and
`finalShape_typed` gives `FieldSetsFresh []` (one example; `finalShape` takes such stores in
every body). -/
example (primitives : Primitives) (globals : GlobalInfo) :
    FinalTree (moveLogical (concretePrimitives primitives globals) Value.IsObject)
        (moveCounted (concretePrimitives primitives globals)) (fun _ => none) (fun _ => []) false
        [(uniqFVarId 1).name] [uniqFVarId 1] slotSetBody ∧
      FieldSetsFresh [] slotSetBody :=
  have h : finalShape (fun _ => none) (fun _ => false) (fun _ => true) (concreteLet .lean64)
      (fun _ => none) false 6 [(uniqFVarId 1).name] [uniqFVarId 1] [] slotSetBody = true := by
    decide
  ⟨FinalTree.ofShape
    (primitives := moveLogical (concretePrimitives primitives globals) Value.IsObject)
    (signs := fun _ => none) (calls := fun _ => none) (fun _ _ h => nomatch h)
    (fun _ _ h => nomatch h)
    (concrete_lets primitives globals _ _) (fun _ _ h => nomatch h) h, (finalShape_typed h).1⟩

/-- `ArgsTyped.bind` at the one owned parameter `ownedParam` of `forwardDecl` bound to an object:
the parameter reads it (one example; `ArgsTyped.bind` holds for every list of parameters). -/
example (primitives : Primitives) (state bound : Runtime.State) (address : Nat)
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) [ownedParam] [.heap address]
      state = some bound) :
    ∃ value, bound.read ownedParam.fvarId = some value ∧ value.IsObject ∧
      ∀ payload, value = .tagged payload →
        ((paramState [ownedParam]).get? ownedParam.fvarId).any (!·.definite) :=
  ArgsTyped.bind ⟨rfl, fun param value h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact And.intro trivial fun _ h => nomatch h⟩
    (by simp) hbind _ (by decide)

/-- From `ownedP`, whose `p` is not definite, the checker accepts the checked `dec p` before
`unreachable`. -/
theorem ownedP_dec_checked (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP
        (.dec (uniqFVarId 1) 1 true false none (.unreach (.const `obj []))) = .ok {} :=
  rfl

/-- `checkCodeWithFuel_dec_checked` at `ownedP_dec_checked`: the premises hold there. -/
example (ctx : Ownership.Ctx) : true = true ∨ ({ kind := .owned 1 } : Var).definite = true :=
  (checkCodeWithFuel_dec_checked (x := uniqFVarId 1) rfl rfl (ownedP_dec_checked ctx)).1

/-- From `ownedP`, whose `p` is not definite, the unchecked `dec p` of `decReturn` stays
rejected (`uncheckedOnScalar`): a variable that may hold a tagged value gets only checked
`dec`s. -/
theorem ownedP_decReturn_rejected (ctx : Ownership.Ctx) :
    Ownership.checkCodeWithFuel 2 ctx ownedP decReturn = .error .uncheckedOnScalar :=
  rfl

/-- `DecsChecked` at `decReturn` from `oneCell`: its `p` holds the object of cell 0, not a
tagged value. -/
theorem decReturn_checked : DecsChecked oneCell decReturn :=
  ⟨fun _ h => by simp [oneCell, State.read] at h, trivial⟩

/-- `DecsChecked` at a checked `dec p` from every state, also one where `p` holds a tagged
value. -/
theorem tagged_checked (logical : Runtime.State) :
    DecsChecked logical (.dec (uniqFVarId 1) 1 true false none (.unreach (.const `obj []))) :=
  ⟨fun _ _ => rfl, trivial⟩

/-- `Final.decsChecked` at the checked `dec p` that the checker accepts from `ownedP`
(`ownedP_dec_checked`): its premises hold there, for every logical state, also one where `p`
holds a tagged value. -/
example (ctx : Ownership.Ctx) (logical : Runtime.State) :
    DecsChecked logical (.dec (uniqFVarId 1) 1 true false none (.unreach (.const `obj []))) :=
  Final.decsChecked (.decrement (.unreach [] _)) logical (ownedP_dec_checked ctx)
    (fun x hx => by rw [List.mem_singleton.mp hx]; rfl)
    (fun x hx _ _ => by rw [List.mem_singleton.mp hx]; rfl)

/-- `Entry.lift_finalTagged` from `oneCell_token_entry`: the counted run of `decReturn` under the
concrete `dec` frees cell 0, returns `.heap 0`, and `Entry` holds at the end for no token (the
statement of `decReturn_lifted_oneCell`, here from the premises of `Entry.lift_finalTagged`). -/
example (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty oneCell
        decReturn resultC ∧
      Lifted (primitives := primitives) [] (.returned (.heap 0) oneCell) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model primitives)) JoinEnv.empty oneCell decReturn
      (.returned (.heap 0) oneCell) :=
    .decrement hread rfl (.return hread)
  refine Entry.lift_finalTagged decReturn_final hexec oneCell_token_entry (fun fvarId hmem => ?_)
    decReturn_checked (by simp [hread, -uniqFVarId]) oneCell_children
  rw [List.mem_singleton.mp hmem]
  exact ⟨_, hread, trivial⟩

/-- `Final.exec_childrenPresent` at `decReturn` from `oneCell` with the token `.heap 0`: the
counted run that frees cell 0 ends in a state whose objects have present children. -/
theorem decReturn_childrenPresent (primitives primitives' : Primitives) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) JoinEnv.empty oneCell
        decReturn resultC ∧
      ∀ value counted', resultC = .returned value counted' → ChildrenPresent counted' := by
  obtain ⟨resultC, hrun, -⟩ := decReturn_lifted_oneCell primitives primitives'
  refine ⟨resultC, hrun, ?_⟩
  rintro value counted' rfl
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  refine Final.exec_childrenPresent decReturn_final hrun (rest := []) oneCell_entry.below ?_
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨_, hread, trivial⟩) oneCell_children
  simpa [hread, -uniqFVarId] using oneCell_token_entry.covers

/-- `Holds.exec_final` at `return p` from `ownedP` on `oneCell`: the counted run that returns
`.heap 0` grows the state and keeps the children of its objects present. -/
theorem oneCell_return_grows (primitives' : Primitives) (ctx : Ownership.Ctx) :
    oneCell.Grows oneCell ∧ ChildrenPresent oneCell := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by simp [oneCell, State.read]
  have hcheck : Ownership.checkCodeWithFuel 1 ctx ownedP (.return (uniqFVarId 1)) = .ok {} := rfl
  exact Holds.exec_final (primitives' := primitives') (joins := JoinEnv.empty) (.return [] _)
    oneCell_holds hcheck (fun _ hx => by cases hx) (fun _ hx => by cases hx) oneCell_children
    (value := .heap 0) (.return hread)

/-- Every call of `constantPrimitives` meets `OwningCall` at all values: the counted state does
not change and the result `box(0)` holds no reference, so the callee drops the references it
owns. -/
theorem constant_owning (primitives : Primitives) (function : Name)
    (values owned borrowed : List Value) :
    OwningCall (constantPrimitives primitives) (constantPrimitives primitives) function values
      owned borrowed := by
  rintro logical logical' result ⟨rfl, rfl⟩
  refine ⟨rfl, fun kept counted hrel hbelow hchildren hcovers hlive _ _ =>
    ⟨counted, ⟨rfl, rfl⟩, ⟨counted, .refl _, Nat.le_refl _, fun _ _ => rfl⟩, hrel, hbelow,
      fun address object references hlookup hrefs => ?_, fun address hmem => ?_, hchildren⟩⟩
  · have hle := ownedAddressCount_le_of_sublist (List.sublist_append_right owned kept) address
    have := hcovers address object references hlookup hrefs
    simp only [ownedAddressCount_cons, Value.ownedAddressCount] at this ⊢
    omega
  · rcases List.mem_cons.mp hmem with h | h
    · cases h
    · exact hlive address (List.mem_append_right _ h)

/-- `Tracks.consumeCall` at `let n := g p` of the scalar type `UInt8` from `ownedP` on `oneCell`
when `g` owns `p` and returns `box(0)` under `constantPrimitives`: the result is not a heap
reference, so `Tracks` holds after the call with `n` a scalar and the token of `p` gone. -/
theorem oneCell_scalarCall (byteOrder : ByteOrder) (primitives : Primitives) :
    ∃ counted', (constantPrimitives primitives).call `g [.heap 0] oneCell counted' (.tagged 0) ∧
      Tracks byteOrder [(uniqFVarId 2, freshVar (.const ``UInt8 [])),
          (uniqFVarId 1, { kind := .owned 0 })] [] []
        (oneCell.write (uniqFVarId 2) (.tagged 0)) (counted'.write (uniqFVarId 2) (.tagged 0)) := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  obtain ⟨-, counted', hcall, htracks, -⟩ :=
    Tracks.consumeCall (primitives := constantPrimitives primitives)
      (primitives' := constantPrimitives primitives) (x := uniqFVarId 2)
      (type := .const ``UInt8 []) oneCell_tracks
      (show consumeArgs ownedP (callOwnedArgs [false] [.fvar (uniqFVarId 1)]) =
        .ok [(uniqFVarId 1, { kind := .owned 0 })] by with_unfolding_all rfl)
      (fun entry hentry => by
        rw [List.mem_singleton.mp hentry]
        decide)
      (show EvalArgs (model (constantPrimitives primitives)) oneCell [.fvar (uniqFVarId 1)]
        [Value.heap 0] from .cons (.fvar hread) .nil)
      (constant_owning primitives `g [.heap 0] [.heap 0] [] _) ⟨rfl, rfl⟩
      (.inr fun _ h => nomatch h) oneCell_children (by simp [oneCell]) (by simp)
  exact ⟨counted', hcall, htracks⟩

/-- `let n := g p` of the scalar type `UInt8`, then `body`. -/
def letCallScalar (body : Code .impure) : Code .impure :=
  .let
    { fvarId := uniqFVarId 2, binderName := `n, type := .const ``UInt8 [],
      value := .fap `g #[.fvar (uniqFVarId 1)] } body

/-- `Tracks.lift_finalTree` at `let n := g p; unreachable` of type `UInt8` (`FinalTree.owningCall`
at a type that is not a reference) from `ownedP` on `oneCell`, when `g` takes `p` owned (the
borrow flags of `callCtx false`) and returns `box(0)` under `constantPrimitives`
(`constant_owning`): the checker accepts the body, `n` is not among the object variables, and the
logical run lifts to a counted run that also reaches `unreachable`. -/
theorem letCallScalarUnreach_lifted (primitives : Primitives) :
    ∃ resultC,
      Exec (model (constantPrimitives primitives).withConcreteReferenceEffects) JoinEnv.empty
        oneCell (letCallScalar (.unreach obj)) resultC ∧
      Lifted (primitives := constantPrimitives primitives) []
        (.unreachable (oneCell.write (uniqFVarId 2) (.tagged 0))) resultC := by
  have hread : oneCell.read (uniqFVarId 1) = some (.heap 0) := by
    simp [oneCell, State.read]
  have hexec : Exec (ghostRC (model (constantPrimitives primitives))) JoinEnv.empty oneCell
      (letCallScalar (.unreach obj)) (.unreachable (oneCell.write (uniqFVarId 2) (.tagged 0))) :=
    .letStep (.fullApply (.cons (.fvar hread) .nil) ⟨rfl, rfl⟩) .unreachable
  refine Exists.imp (fun _ => And.imp_right And.left) <|
    Tracks.lift_finalTree (owned := false) (signs := signature (callCtx false))
    (fits := fun _ => [])
    (objects := fun _ => [])
    (jumping := false) (grows := false) (names := [(uniqFVarId 1).name]) (vars := [])
    (.owningCall (flags := [false]) rfl rfl rfl (by with_unfolding_all rfl)
      (fun state values owned borrowed _ _ _ _ =>
        constant_owning primitives `g values owned borrowed state)
      (fun _ _ _ _ _ _ hcall => by
        obtain ⟨-, rfl⟩ := hcall
        exact (ite_eq_right (by with_unfolding_all decide)).mpr fun _ h => nomatch h)
        (by decide)
      (.final (.unreach [] obj) fun _ hx => nomatch hx))
    (fuel := 2) (ctx := callCtx false) (jumps := fun _ _ _ => False)
    (fun h => nomatch h.1) (fun _ _ h => h) (fun _ _ _ _ => ctorsAt_nil _ _)
    (fun h => nomatch h) hexec
    (by simp only [LetsHold, LetTyped]; simp)
    (by simp [CasesFit])
    oneCell_tracks (by with_unfolding_all rfl) (by simp [ownedP])
    (NoSwitch.of_noFlags (by decide))
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun h => nomatch h)
    (Backed.ownedP_backed [] oneCell oneCell) oneCell_children

/-- `FinalTree.ofShape` at `let n := g p; unreachable` of type `UInt8` from the variable `p`,
which `finalShape` accepts with `scalar g` (by `decide`), over the calls of `constantPrimitives`,
which return `box(0)`, not a heap reference: the body is a `FinalTree` whose owning call `n`
does not join the object variables. -/
example (primitives : Primitives) :
    FinalTree (constantPrimitives primitives) (constantPrimitives primitives)
      (fun _ => some [false]) (fun _ => []) false [(uniqFVarId 1).name] []
      (letCallScalar (.unreach obj)) :=
  FinalTree.ofShape (signs := fun _ => some [false]) (scalar := fun _ => true)
    (tagged := fun _ => false) (lets := fun _ => false) (calls := fun _ => none) (fuel := 2)
    (fresh := [])
    (fun function _ _ _ _ state values owned borrowed _ _ _ _ =>
      constant_owning primitives function values owned borrowed state)
    (fun _ _ _ _ _ _ _ _ _ h => (ite_eq_left (by with_unfolding_all rfl)).mpr
      fun _ hv => nomatch h.2.symm.trans hv)
    (fun _ h => nomatch h) (fun _ _ h => nomatch h) (by decide)

/-- `FinalTree.ofShape` at `let n := g p; unreachable` of type `UInt8` from the variable `p`,
which `finalShape` accepts with `g` of the class `persistent` and no borrow flags (by `decide`),
over the calls of `constantPrimitives`, whose result `box(0)` is persistent: every function meets
`CallPremise` at `persistent` (`constantPrimitives_concrete`,
`constantPrimitives_resultPersistent`), and the call is a `FinalTree.call` (one example;
`FinalTree.ofShape` takes the calls with a class in every body). -/
example (primitives : Primitives) :
    FinalTree (constantPrimitives primitives) (constantPrimitives primitives) (fun _ => none)
      (fun _ => []) false [(uniqFVarId 1).name] [] (letCallScalar (.unreach obj)) :=
  FinalTree.ofShape (primitives := constantPrimitives primitives)
    (primitives' := constantPrimitives primitives) (signs := fun _ => none)
    (scalar := fun _ => true) (tagged := fun _ => false) (lets := fun _ => false)
    (calls := fun _ => some .persistent)
    (fuel := 2) (fresh := []) (fun _ _ h => nomatch h)
    (fun _ _ h => nomatch h)
    (fun _ h => nomatch h)
    (fun function kind hkind => by
      obtain rfl := Option.some.inj hkind
      exact fun values => ⟨constantPrimitives_concrete primitives function values,
        constantPrimitives_resultPersistent primitives function values⟩)
    (by decide)

/-- `ModelClass.premise` at `Nat.decEq`, a comparison of the class `persistent`: the source
model's calls of `Nat.decEq` meet `CallPremise` at `persistent` (one example; `ModelClass.premise`
covers every extern of `ModelClass` at every list of argument values). -/
example : CallPremise Model.prims Model.prims ``Nat.decEq .persistent :=
  (ModelClass.comparison .eq).premise

/-- `ModelClass.premise` at `USize.toNat`, a conversion of the class `tagged` (one example). -/
example : CallPremise Model.prims Model.prims ``USize.toNat .tagged :=
  ModelClass.usizeToNat.premise

open CertiLean.CompCert.V318.Concrete.Runtime.Contract in
/-- `NatComparison.prim_of_rep` at the tagged numbers `1` and `2`: `Nat.decLt` steps to `true`
from every state (one example of the step of a comparison on represented numbers). -/
example (state : Runtime.State) :
    Model.Prim ``Nat.decLt [.tagged 1, .tagged 2] state state (Model.boolVal true) :=
  NatComparison.prim_of_rep .lt (a := 1) (b := 2) ⟨1, rfl, .inl ⟨by decide, rfl⟩⟩
    ⟨2, rfl, .inl ⟨by decide, rfl⟩⟩

open CertiLean.CompCert.V318.Concrete.Runtime.Contract in
/-- `NumberDomain.rep_counted` at the tagged number `1` and the state related to itself
(`Rel.refl`), where no object needs to be present (one example). -/
example (state : Runtime.State) : NumberDomain.nat.Rep state 1 (.tagged 1) :=
  NumberDomain.nat.rep_counted (Rel.refl state) ⟨1, rfl, .inl ⟨by decide, rfl⟩⟩
    fun _ h => nomatch h

/-- `let b := Nat.decEq p p` of the type `UInt8`, then `body`. -/
def letDecEq (body : Code .impure) : Code .impure :=
  .let
    { fvarId := uniqFVarId 2, binderName := `b, type := .const ``UInt8 [],
      value := .fap ``Nat.decEq #[.fvar (uniqFVarId 1), .fvar (uniqFVarId 1)] } body

/-- `FinalTree.ofShape` at `let b := Nat.decEq p p; unreachable` from the variable `p` under the
source model on both sides, which `finalShape` accepts with `Nat.decEq` of the class
`persistent` (by `decide`): the premise of the class is `ModelClass.premise`, and no function has
borrow flags, so no call needs `OwningCall` or a result condition (one example;
`ModelClass.premise` holds for every extern of `ModelClass`). -/
example :
    FinalTree Model.prims Model.prims (fun _ => none) (fun _ => []) false [(uniqFVarId 1).name] []
      (letDecEq (.unreach obj)) :=
  FinalTree.ofShape (primitives := Model.prims) (primitives' := Model.prims)
    (signs := fun _ => none) (scalar := fun _ => true) (tagged := fun _ => false)
    (lets := fun _ => false)
    (calls := fun function => if function = ``Nat.decEq then some .persistent else none)
    (fuel := 2) (fresh := []) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun _ h => nomatch h)
    (fun function kind hkind => by
      by_cases hname : function = ``Nat.decEq
      · subst hname
        obtain rfl : CallClass.persistent = kind := by simpa using hkind
        exact (ModelClass.comparison .eq).premise
      · simp [hname] at hkind)
    (by decide)

/-- The declaration `same p := let b := Nat.decEq p p; return b` (`letDecEq`) of the type `UInt8`,
whose one parameter `p` is `ownedParam` borrowed. -/
def sameDecl : Decl .impure where
  toSignature :=
    { name := `same, levelParams := [], type := .const ``UInt8 [],
      params := #[{ ownedParam with borrow := true }] }
  value := .code (letDecEq (.return (uniqFVarId 2)))
  recursive := false
  inlineAttr? := none

/-- The program of the one declaration `sameDecl`. -/
def sameProgram : Source.Program := { decls := [sameDecl], prims := [] }

/-- The witness that both parameters of `Nat.decEq` are borrowed: the checker asks a signature of
every function that a body calls (`Rule.unknownSignature`). -/
def sameWitness : Witness := { imports := [(``Nat.decEq, [true, true])] }

/-- `OwningCall.closedModel` at the program `[sameDecl]`, which the checker accepts with
`sameWitness` and whose body `finalShape` accepts with `Nat.decEq` of the class `persistent` (both
by `decide`): every closed call of `same` meets `OwningCall` against the counted calls of the source
model closed over the program, with no owned argument and the first argument borrowed, and returns a
value that is not a heap reference. `Nat.decEq` has borrow flags and a class, so it needs no
`OwningCall`, and `same` is no primitive of the source model; the call in the body is a closed call
of `Nat.decEq`, a function with a class, so its result is no heap reference
(`ModelClass.closedCall_inv`). One example: `OwningCall.closedModel` holds at every program that
meets its premises. -/
theorem same_closed (function : Name) (values : List Value) (hsame : function = `same) :
    OwningCall { Model.prims with
        call := closedCall (rt := ghostRC (model Model.prims)) sameProgram.decls Model.prims.call
          Model.enter Model.leave }
      (closedCounted sameProgram.decls Model.prims) function values [] (values.take 1) ∧
    ∀ state state' result, closedCall (rt := ghostRC (model Model.prims)) sameProgram.decls
        Model.prims.call Model.enter Model.leave function values state state' result →
      ∀ address, result ≠ .heap address := by
  have hcalls : ∀ d ∈ sameProgram.decls,
      (if d.name = ``Nat.decEq then some CallClass.persistent else none) = none := by
    intro d hd
    simp only [sameProgram, List.mem_singleton] at hd
    subst hd
    decide
  have hclass : ∀ function kind,
      (if function = ``Nat.decEq then some CallClass.persistent else none) = some kind →
        ModelClass function kind := by
    intro function kind hkind
    by_cases hname : function = ``Nat.decEq
    · subst hname
      obtain rfl : CallClass.persistent = kind := by simpa using hkind
      exact ModelClass.comparison .eq
    · simp [hname] at hkind
  refine OwningCall.closedModel (P := sameProgram) (W := sameWitness) (owned := fun _ _ => [])
    (borrowed := fun _ values => values.take 1) (scalar := fun _ => true)
    (tagged := fun _ => false) (lets := fun _ => false)
    (calls := fun function => if function = ``Nat.decEq then some .persistent else none)
    (pending := fun _ => []) (Q := fun _ _ _ _ result => ∀ address, result ≠ .heap address)
    (by decide) (by decide) (by decide) ?_ (fun _ _ _ h => nomatch h) (fun _ h => nomatch h) hcalls
    hclass ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ h => h) ?_ function (by subst hsame; decide) values
  · intro d hd body hval
    simp only [sameProgram, List.mem_singleton] at hd
    subst hd
    obtain rfl : body = letDecEq (.return (uniqFVarId 2)) := by
      injection hval with h
      exact h.symm
    decide
  · intro entry hentry
    simp only [sameWitness, List.mem_singleton] at hentry
    subst hentry
    simp
  · intro d hd
    simp only [sameProgram, List.mem_singleton] at hd
    subst hd
    decide
  · intro d hd values
    simp only [sameProgram, List.mem_singleton] at hd
    subst hd
    cases values <;> rfl
  · intro d hd values
    simp only [sameProgram, List.mem_singleton] at hd
    subst hd
    cases values <;> rfl
  · intro R hsub _ d hd body hval values state bound result final hbind hexec
    simp only [sameProgram, List.mem_singleton] at hd
    subst hd
    obtain rfl : body = letDecEq (.return (uniqFVarId 2)) := by
      injection hval with h
      exact h.symm
    obtain ⟨state', value, hvalue, hnext⟩ :=
      (Exec.let_iff (withCall (ghostRC (model Model.prims)) R) _ _ _ _ _).mp hexec
    obtain ⟨arguments, -, hcall⟩ :=
      evalLet_fap_inv (rt := withCall (ghostRC (model Model.prims)) R) hvalue
    obtain ⟨value', hread, hresult⟩ :=
      (Exec.return_iff (withCall (ghostRC (model Model.prims)) R) _ _ _ _).mp hnext
    have hres : result = value := by
      injection hresult with h
      rw [h]
      exact (Option.some.inj
        (by simpa [Source.withCall, ghostRC, model, State.read, State.write] using hread)).symm
    refine ⟨fun _ _ _ => False, fun _ h => (nomatch h), by simp [letDecEq, CasesFit], ?_,
      hres ▸ (ModelClass.closedCall_inv (function := ``Nat.decEq) (kind := .persistent) hcalls
        hclass (by decide) (hsub _ _ _ _ _ hcall)).2⟩
    intro param value hmem hnone
    cases values with
    | nil => cases hmem
    | cons v rest =>
      simp only [sameDecl, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
        Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact absurd hnone (by decide)

end CertiLeanTest.Ownership.Call
