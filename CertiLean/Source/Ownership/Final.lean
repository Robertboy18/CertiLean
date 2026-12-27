/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Locals
public import CertiLean.Source.Ownership.Backed
public import CertiLean.Source.Ownership.Closure
public import CertiLean.Source.Ownership.Decrement
public import CertiLean.Source.Ownership.ReuseBody

import all CertiLean.Runtime.Box
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Basic

/-!
# The lift of a run of a checked body that ends in `dec`s

`Entry.lift_final` (`Ownership/Invariant.lean`) lifts every logical run of a body
`dec x₁; …; dec xₙ; return y` (`Final pending code`) to a counted run with the concrete `dec`,
under the premise that the values of `x₁, …, xₙ` are, up to order, among the tokens of `Entry`.
This module derives that premise from the ownership checker (`Source.Ownership.check`, walk
`checkCodeWithFuel`), for every program and every such body:

* `Final.check_tokens`: when the checker accepts `Final pending code` from a state without
  repeated variables, in which every variable of `pending` has a kind that holds references
  (`takesTokenAt`), the variables `pre` of the `dec`s of `code` (a sublist of `pending` in its
  elements) have values that are, up to order, among the tokens of the state (`tokensOf`): each
  accepted `dec` takes a token of its variable (`checkCodeWithFuel_dec_takes`); when `code`
  returns `x` (`finalReturn?`), the other tokens are the value of `x` if `x` takes a token and
  none otherwise (`tokensOf_perm_of_return`).
* `Holds.lift_final`: from `Holds` (the checker state describes the logical state, related to
  the counted one) with no reuse cells, the checker's acceptance of `Final pending code`, the
  same kinds, variables of `pending` that hold objects and a counted heap whose objects have
  present children, every logical run of the body lifts to a counted run with the same outcome,
  at the end of which `Entry` holds for the frame and some further tokens (`Lifted`).
* `Holds.lift_finalOwned`: the same lift, where at a return of a variable whose kind takes a
  token the returned value is also among the tokens at the end (`LiftedOwned`, through
  `Final.read_returned`), so a callee body that returns an object it owns leaves the result's
  reference covered; `Holds.lift_final` is its corollary.
* `Holds.lift_finalTagged`: `Holds.lift_finalOwned` for variables of `pending` that hold objects
  or tagged values (`Value.IsObject`), when none that holds a tagged value is definite;
  `Holds.lift_finalOwned` is its corollary. A variable of type `tobj` may hold a boxed scalar
  (a tagged value): the checker gives it `definite := false` (`refType`) and accepts a `dec x`
  with `check = false` only when `x` is definite (`rcFlags`;
  `checkCodeWithFuel_dec_checked`), and the counted model releases nothing at a checked `dec` of
  a tagged value (`ReferenceDecrement.taggedChecked`). `Final.decsChecked` gives from the
  checker's acceptance that every `dec` of a tagged value is checked (`DecsChecked`), the
  premise of `Entry.lift_finalTagged` (`Ownership/Invariant.lean`).
* `Tracks.lift_finalReturned`: from `Tracks` (with the value invariant), the returned value is
  among the tokens at the end at every return (`LiftedOwned true`): a result of kind `scalar` or
  `persistent` names no counted object at the end (`Final.check_kind`, `Final.exec_retains`,
  `Entry.cons_persistent`).
* `Final.exec_childrenPresent`: every counted run of such a body that returns, from a state that
  covers the released references, keeps the synchronous children of every object present
  (`SynchronousRelease.childrenPresent`: a release frees only objects that no remaining object
  owns); `State.Grows.refl` and `State.Grows.trans` compose the heap effect of the steps of a run
  (`State.Grows`: counts changed, objects freed, objects added), and `State.Grows.replaceObject`
  adds a store into an object that the run added.
* `Holds.exec_final`: from `Holds` and the checker's acceptance, every counted run of such a body
  that returns grows the counted state and keeps the children of its objects present.

* `FinalTree`: a tree of `let`s, `inc`s, `cases` and join points whose leaves are such bodies
  (each node under a premise on the primitives), or, with `jumps = true`, also jumps to the join
  points of the context in place of join points, and calls under the callee's contract
  `OwningCallFrom` at the borrow flags `signs`; its lifts are in `Ownership/Tree.lean` (with no such
  calls) and `Ownership/TreeValues.lean`.

So for the bodies of `Final` the checker's acceptance gives the ownership invariant along the
whole run.
The premise on the kinds excludes a `dec` of a scalar, a persistent value or a reset token, whose
value the checker does not count as a token; the premise that the values are objects is the one
of `Entry.lift_finalTagged`.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- The variable that `code` returns after its leading `dec`s: `some x` at `return x`, `none` at
`unreachable` and at every other code. -/
def finalReturn? : Code .impure → Option FVarId
  | .return x => some x
  | .dec _ _ _ _ _ next => finalReturn? next
  | _ => none

/-- When the checker accepts `Final pending code` from a state without repeated variables in
which every variable of `pending` has a kind that holds references, the variables `pre` of the
`dec`s of `code`, all in `pending`, have values that are, up to order, among the tokens of the
state, and the other tokens `extra` are, when `code` returns `x`, the value of `x` if `x` takes
a token (`takesTokenAt`) and none otherwise. -/
theorem Final.check_tokens {pending : List FVarId} {code : Code .impure}
    (hfinal : Final pending code) (logical : Runtime.State) :
    ∀ {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out},
      (state.map (·.1)).Nodup → checkCodeWithFuel fuel ctx state code = .ok out →
      (∀ x ∈ pending, takesTokenAt state x = true) →
      ∃ pre, Final pre code ∧ (∀ x ∈ pre, x ∈ pending) ∧
        ∃ extra, (pre.filterMap logical.read ++ extra).Perm (tokensOf logical state) ∧
          ∀ x, finalReturn? code = some x →
            extra.Perm (if takesTokenAt state x then (logical.read x).toList else []) := by
  induction hfinal with
  | «return» pending fvarId =>
      intro fuel _ state _ hnodup hcheck _
      refine ⟨[], .return [] fvarId, by simp, tokensOf logical state, by simp, ?_⟩
      intro x hx
      cases hx
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨state', hconsume, hno⟩ := checkCodeWithFuel_return hcheck
      obtain ⟨var, hget, -⟩ := consume_eq_ok hconsume
      simp only [takesTokenAt, hget]
      exact tokensOf_perm_of_return logical hnodup hconsume hno hget
  | unreach pending type =>
      intro _ _ state _ _ _ _
      exact ⟨[], .unreach [] type, by simp, tokensOf logical state, by simp,
        fun _ hx => by simp [finalReturn?] at hx⟩
  | @decrement pending x check next hnext ih =>
      intro fuel ctx state out hnodup hcheck htakes
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      have hx := htakes x List.mem_cons_self
      unfold takesTokenAt at hx
      cases hget : state.get? x with
      | none => simp [hget] at hx
      | some var =>
      rw [hget] at hx
      obtain ⟨var', htokens, htakes', hnext'⟩ := checkCodeWithFuel_dec_takes hget hx hcheck
      have hsame := takesTokenAt_set (htakes'.trans hx.symm) hnodup hget
      obtain ⟨pre, hpre, hsub, extra, hperm, hreturn⟩ := ih (by rw [keys_set]; exact hnodup) hnext'
        (fun y hy => (hsame y).trans (htakes y (List.mem_cons_of_mem _ hy)))
      obtain ⟨others, hbefore, hafter⟩ := tokensOf_set logical x var' hnodup hget
      refine ⟨x :: pre, .decrement hpre, ?_, extra, ?_, fun y hy => by
        simpa only [hsame y] using hreturn y hy⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub y hy)
      · refine List.Perm.trans ?_ hbefore.symm
        cases hread : logical.read x with
        | none =>
            have hzero : ∀ w, varTokens logical x w = [] := fun w => by simp [varTokens, hread]
            simpa [List.filterMap_cons, hread, hzero] using
              hperm.trans (by simpa [hzero] using hafter)
        | some value =>
            have hvar : varTokens logical x var = value :: varTokens logical x var' := by
              simp only [varTokens, hread, ← htokens, List.replicate_succ]
            rw [hvar, List.filterMap_cons, hread, List.cons_append, List.cons_append]
            exact (hperm.trans hafter).cons value

/-- For `Final` code: a logical run under `ghostRC (model primitives)` that returns `value` ends
in `return x` (`finalReturn?`), and `value` is the value that `x` has before the `dec`s, which
keep the logical state. -/
theorem Final.read_returned {primitives : Primitives} {joins : JoinEnv} {pending : List FVarId}
    {code : Code .impure} {logical : Runtime.State}
    {result : ExecResult (ghostRC (model primitives))} (hfinal : Final pending code)
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {value : Runtime.Value} {logical' : Runtime.State}
    (hresult : result = .returned value logical') :
    ∃ x, finalReturn? code = some x ∧ logical.read x = some value := by
  induction hfinal generalizing result with
  | «return» pending fvarId =>
      obtain ⟨value', hread, rfl⟩ := (Exec.return_iff _ _ _ _ _).mp hexec
      injection hresult with hvalue
      exact ⟨fvarId, rfl, hvalue ▸ hread⟩
  | unreach pending type =>
      rw [(Exec.unreachable_iff _ _ _ _ _).mp hexec] at hresult
      cases hresult
  | decrement hnext ih =>
      obtain ⟨_, logical'', _, hghost, hnext'⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      have hsame : logical'' = logical := hghost
      rw [hsame] at hnext'
      exact ih hnext' hresult

/-- For `Final` code that the checker accepts from a state without repeated variables in which
every variable of `pending` takes a token: when `code` returns `x` and `x` takes no token, its
record has kind `scalar` or `persistent` (the `dec`s change only the records of the variables of
`pending`, which take tokens). -/
theorem Final.check_kind {pending : List FVarId} {code : Code .impure}
    (hfinal : Final pending code) :
    ∀ {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out},
      (state.map (·.1)).Nodup → checkCodeWithFuel fuel ctx state code = .ok out →
      (∀ x ∈ pending, takesTokenAt state x = true) →
      ∀ x, finalReturn? code = some x → takesTokenAt state x = false →
        ∃ var, state.get? x = some var ∧ (var.kind = .scalar ∨ var.kind = .persistent) := by
  induction hfinal with
  | «return» pending fvarId =>
      intro fuel _ state _ _ hcheck _ x hx hfalse
      cases hx
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      obtain ⟨state', hconsume, -⟩ := checkCodeWithFuel_return hcheck
      obtain ⟨var, hget, -⟩ := consume_eq_ok hconsume
      exact ⟨var, hget,
        kind_of_consume hconsume hget (by simpa only [takesTokenAt, hget] using hfalse)⟩
  | unreach pending type =>
      intro _ _ _ _ _ _ _ _ hx
      simp [finalReturn?] at hx
  | @decrement pending x check next hnext ih =>
      intro fuel ctx state out hnodup hcheck htakes y hy hfalse
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      have hne : x ≠ y := by
        rintro rfl
        simp [htakes x List.mem_cons_self] at hfalse
      have hx := htakes x List.mem_cons_self
      unfold takesTokenAt at hx
      cases hget : state.get? x with
      | none => simp [hget] at hx
      | some var =>
      rw [hget] at hx
      obtain ⟨var', -, htakes', hnext'⟩ := checkCodeWithFuel_dec_takes hget hx hcheck
      have hsame := takesTokenAt_set (htakes'.trans hx.symm) hnodup hget
      obtain ⟨found, hfound, hkind⟩ := ih (by rw [keys_set]; exact hnodup) hnext'
        (fun z hz => (hsame z).trans (htakes z (List.mem_cons_of_mem _ hz))) y hy
        ((hsame y).trans hfalse)
      exact ⟨found, by rwa [get?_set_of_ne _ hne] at hfound, hkind⟩

/-- For `Final` code: a counted run under `Runtime.model` with the concrete `dec` that returns
ends in a state that retains the objects of the first one (`State.Retains`): its `dec`s change
counts and free objects only. -/
theorem Final.exec_retains {primitives' : Primitives} {joins : JoinEnv} {pending : List FVarId}
    {code : Code .impure} (hfinal : Final pending code) {counted counted' : Runtime.State}
    {value : Runtime.Value}
    (hexec : Exec (model primitives'.withConcreteReferenceEffects) joins counted code
      (.returned value counted')) : counted.Retains counted' := by
  induction hfinal generalizing counted with
  | «return» pending fvarId =>
      obtain ⟨_, -, hresult⟩ := (Exec.return_iff _ _ _ _ _).mp hexec
      injection hresult with _ hstate
      rw [hstate]
      exact .refl _
  | unreach pending type => cases (Exec.unreachable_iff _ _ _ _ _).mp hexec
  | decrement hnext ih =>
      obtain ⟨_, mid, _, hdecrement, hnext'⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      exact (ReferenceDecrement.retains hdecrement).trans (ih hnext')

/-- `Entry` for `tokens` gives `Entry` with a persistent value in front: a value that names no
counted object adds nothing to the owned count of any counted object. -/
theorem Entry.cons_persistent {tokens : List Runtime.Value} {logical counted : Runtime.State}
    {value : Runtime.Value} (h : Entry tokens logical counted)
    (hpersistent : counted.Persistent value) :
    Entry (value :: tokens) logical counted := by
  refine ⟨h.rel, h.below, fun address object references hlookup hreferences => ?_,
    fun address hmem => ?_⟩
  · rw [ownedAddressCount_cons, hpersistent.ownedAddressCount_eq_zero hlookup hreferences,
      Nat.zero_add]
    exact h.covers address object references hlookup hreferences
  · rcases List.mem_cons.1 hmem with hvalue | hmem
    · obtain ⟨object, hlookup, -⟩ := hpersistent address hvalue.symm
      simp [hlookup]
    · exact h.live address hmem

/-- `LiftedOwned owned tokens result resultC`: `Lifted` for `tokens`, where at a return of
`value` the tokens at the end also hold `value` in front of `tokens` when `owned`. -/
def LiftedOwned {primitives primitives' : Primitives} (owned : Bool) (tokens : List Runtime.Value)
    (result : ExecResult (ghostRC (model primitives))) (resultC : ExecResult (model primitives')) :
    Prop :=
  match result with
  | .returned value _ => Lifted (if owned then value :: tokens else tokens) result resultC
  | .unreachable _ => Lifted tokens result resultC

/-- `LiftedOwned` gives `Lifted` for the same tokens. -/
theorem LiftedOwned.lifted {primitives primitives' : Primitives} {owned : Bool}
    {tokens : List Runtime.Value} {result : ExecResult (ghostRC (model primitives))}
    {resultC : ExecResult (model primitives')} (h : LiftedOwned owned tokens result resultC) :
    Lifted tokens result resultC := by
  cases result with
  | returned value _ =>
      cases owned with
      | false => exact h
      | true => exact Lifted.append (extra := [value]) h
  | unreachable _ => exact h

/-- `Lifted` is `LiftedOwned` without the returned value. -/
theorem LiftedOwned.of_lifted {primitives primitives' : Primitives} {tokens : List Runtime.Value}
    {result : ExecResult (ghostRC (model primitives))} {resultC : ExecResult (model primitives')}
    (h : Lifted tokens result resultC) : LiftedOwned false tokens result resultC := by
  cases result <;> exact h

/-- `LiftedOwned` with the returned value gives `LiftedOwned` for every flag. -/
theorem LiftedOwned.weaken {primitives primitives' : Primitives} {owned : Bool}
    {tokens : List Runtime.Value} {result : ExecResult (ghostRC (model primitives))}
    {resultC : ExecResult (model primitives')} (h : LiftedOwned true tokens result resultC) :
    LiftedOwned owned tokens result resultC := by
  cases owned with
  | false => exact .of_lifted h.lifted
  | true => exact h

/-- `LiftedOwned` for more tokens is `LiftedOwned` for fewer tokens. -/
theorem LiftedOwned.append {primitives primitives' : Primitives} {owned : Bool}
    {tokens extra : List Runtime.Value} {result : ExecResult (ghostRC (model primitives))}
    {resultC : ExecResult (model primitives')}
    (h : LiftedOwned owned (extra ++ tokens) result resultC) :
    LiftedOwned owned tokens result resultC := by
  cases result with
  | returned value _ =>
      cases owned with
      | false => exact Lifted.append (extra := extra) h
      | true =>
          exact Lifted.append (extra := extra)
            (Lifted.perm (tokens := value :: (extra ++ tokens)) h List.perm_middle.symm)
  | unreachable _ => exact Lifted.append (extra := extra) h

/-- An accepted `dec x` of a variable whose kind holds references is checked (`check = true`)
unless the variable is `definite`, an object of the heap by its type; the rest of the body is
accepted from the state where `x` has its record with a kind that holds references. -/
theorem checkCodeWithFuel_dec_checked {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
    {next : Code .impure} {out : Out} {var : Var} (hget : state.get? x = some var)
    (htakes : takesToken var.kind = true)
    (h : checkCodeWithFuel (fuel + 1) ctx state
      (.dec x count check persistent objects next) = .ok out) :
    (check = true ∨ var.definite = true) ∧ ∃ kind, takesToken kind = true ∧
      checkCodeWithFuel fuel ctx (state.set x { var with kind }) next = .ok out := by
  simp only [checkCodeWithFuel, bind, Except.bind, require] at h
  split at h
  · cases h
  · rename_i hcount
    split at hcount
    · split at h
      · cases h
      · rename_i var0 hlookup
        obtain rfl : var0 = var := Option.some.inj ((get?_of_lookup hlookup).symm.trans hget)
        split at h
        · rename_i hkind
          simp [hkind, takesToken] at htakes
        · cases h
        · split at h
          · cases h
          · rename_i var1 hreference
            obtain rfl : var1 = var0 :=
              Option.some.inj ((get?_of_requireCounted hreference).symm.trans hget)
            split at h
            · cases h
            · rename_i hflags
              refine ⟨?_, ?_⟩
              · simp only [rcFlags, require, bind, Except.bind] at hflags
                revert hflags
                cases check <;> cases var1.definite <;> split <;> simp
              · split at h
                · cases h
                · split at h
                  · rename_i hpersistent
                    simp [beq_persistent_of_takesToken htakes] at hpersistent
                  · split at h
                    · cases h
                    · rename_i hconsume
                      simp only [consume, lookup, hget, bind, Except.bind] at hconsume
                      split at hconsume
                      all_goals first
                        | (cases hconsume; done)
                        | (simp [takesToken, *] at htakes; done)
                        | (cases hconsume; exact ⟨_, by simp [takesToken], h⟩)
    · cases hcount

/-- Setting `x` in a state that has a record of `x` gives `x` the new record. -/
theorem get?_set_self {x : FVarId} {var : Var} (var' : Var) :
    ∀ {state : Ownership.State}, state.get? x = some var → (state.set x var').get? x = some var'
  | [], h => by simp [Ownership.State.get?] at h
  | (z, w) :: rest, h => by
      rw [get?_cons] at h
      rw [set_cons]
      cases hz : (z == x)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, get?_cons] at h ⊢
        exact get?_set_self var' h
      · simp [get?_cons]

/-- When the checker accepts `Final pending code` from a state in which every variable of
`pending` has a kind that holds references, and no variable of `pending` that holds a tagged
value in `logical` is definite, every `dec` of `code` of a variable holding a tagged value is
checked (`DecsChecked logical code`). -/
theorem Final.decsChecked {pending : List FVarId} {code : Code .impure}
    (hfinal : Final pending code) (logical : Runtime.State) :
    ∀ {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out},
      checkCodeWithFuel fuel ctx state code = .ok out →
      (∀ x ∈ pending, takesTokenAt state x = true) →
      (∀ x ∈ pending, ∀ payload, logical.read x = some (.tagged payload) →
        (state.get? x).any (!·.definite)) →
      DecsChecked logical code := by
  induction hfinal with
  | «return» => intros; trivial
  | unreach => intros; trivial
  | @decrement pending x check next hnext ih =>
      intro fuel ctx state out hcheck htakes hdefinite
      cases fuel with
      | zero => simp [checkCodeWithFuel] at hcheck
      | succ fuel =>
      have hx := htakes x List.mem_cons_self
      unfold takesTokenAt at hx
      cases hget : state.get? x with
      | none => simp [hget] at hx
      | some var =>
      rw [hget] at hx
      obtain ⟨hflag, kind, hkind, hnext'⟩ := checkCodeWithFuel_dec_checked hget hx hcheck
      have hindef : ∀ payload, logical.read x = some (.tagged payload) → var.definite = false :=
        fun payload hread => by simpa [hget] using hdefinite x List.mem_cons_self payload hread
      refine ⟨fun payload hread => ?_, ih hnext' (fun y hy => ?_) (fun y hy payload hread => ?_)⟩
      · rcases hflag with hflag | hflag
        · exact hflag
        · simp [hindef payload hread] at hflag
      · unfold takesTokenAt
        by_cases hyx : y = x
        · subst hyx
          rw [get?_set_self _ hget]
          exact hkind
        · rw [get?_set_of_ne _ (Ne.symm hyx)]
          exact htakes y (List.mem_cons_of_mem _ hy)
      · by_cases hyx : y = x
        · subst hyx
          rw [get?_set_self _ hget]
          simpa using hindef payload hread
        · rw [get?_set_of_ne _ (Ne.symm hyx)]
          exact hdefinite y (List.mem_cons_of_mem _ hy) payload hread

/-- For `Final` code that the checker accepts: from `Holds` with no reuse cells, when every
variable of `pending` has a kind that holds references and holds an object or a tagged value in
the logical state, no variable of `pending` that holds a tagged value is definite, and every
counted object has synchronous children that are tagged values or present objects,
every logical run of the body under `ghostRC (model primitives)` lifts to a counted run under
`Runtime.model primitives'` with the concrete `dec` that returns the same value (or reaches
`unreachable`), with `Entry` at the end for some tokens in front of the frame; when the body
returns a variable whose kind takes a token, the returned value is also among the tokens at the
end (`LiftedOwned`): the result's reference stays covered. -/
theorem Holds.lift_finalTagged {primitives primitives' : Primitives} {joins : JoinEnv}
    {pending : List FVarId} {code : Code .impure} {logical : Runtime.State}
    {result : ExecResult (ghostRC (model primitives))} (hfinal : Final pending code)
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out}
    {frame : List Runtime.Value} {counted : Runtime.State}
    (h : Holds state frame [] logical counted)
    (hcheck : checkCodeWithFuel fuel ctx state code = .ok out)
    (htakes : ∀ x ∈ pending, takesTokenAt state x = true)
    (hpending : ∀ x ∈ pending, ∃ value, logical.read x = some value ∧ value.IsObject)
    (hdefinite : ∀ x ∈ pending, ∀ payload, logical.read x = some (.tagged payload) →
      (state.get? x).any (!·.definite))
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
      LiftedOwned ((finalReturn? code).any (takesTokenAt state)) frame result resultC := by
  obtain ⟨pre, hpre, hsub, extra, hperm, hreturn⟩ :=
    hfinal.check_tokens logical h.nodup hcheck htakes
  obtain ⟨resultC, hrun, hlifted⟩ :=
    Entry.lift_finalTagged (primitives' := primitives') (rest := extra ++ frame)
      hpre hexec h.entry (fun x hx => hpending x (hsub x hx))
      (hpre.decsChecked logical hcheck (fun x hx => htakes x (hsub x hx))
        (fun x hx => hdefinite x (hsub x hx)))
      (by rw [← List.append_assoc]; exact hperm.append_right frame) hchildren
  refine ⟨resultC, hrun, ?_⟩
  cases result with
  | unreachable _ => exact hlifted.append
  | returned value logical' =>
      show Lifted _ _ resultC
      obtain ⟨x, hx, hread⟩ := hfinal.read_returned hexec rfl
      have hextra := hreturn x hx
      rw [hread] at hextra
      rw [hx]
      refine hlifted.perm ?_
      simp only [Option.any_some]
      by_cases htake : takesTokenAt state x = true
      · simp only [htake, ↓reduceIte] at hextra ⊢
        exact hextra.append_right frame
      · simp only [htake, Bool.false_eq_true, ↓reduceIte] at hextra ⊢
        simpa using hextra.append_right frame

/-- `Holds.lift_finalTagged` for variables of `pending` that hold objects of the heap: for
`Final` code that the checker accepts, from `Holds` with no reuse cells, when every variable of
`pending` has a kind that holds references and holds an object of the heap in the logical state,
and every counted object has synchronous children that are tagged values or present objects,
every logical run of the body under `ghostRC (model primitives)` lifts to a counted run under
`Runtime.model primitives'` with the concrete `dec` that returns the same value (or reaches
`unreachable`), with `Entry` at the end for some tokens in front of the frame; when the body
returns a variable whose kind takes a token, the returned value is also among the tokens at the
end (`LiftedOwned`): the result's reference stays covered. -/
theorem Holds.lift_finalOwned {primitives primitives' : Primitives} {joins : JoinEnv}
    {pending : List FVarId} {code : Code .impure} {logical : Runtime.State}
    {result : ExecResult (ghostRC (model primitives))} (hfinal : Final pending code)
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out}
    {frame : List Runtime.Value} {counted : Runtime.State}
    (h : Holds state frame [] logical counted)
    (hcheck : checkCodeWithFuel fuel ctx state code = .ok out)
    (htakes : ∀ x ∈ pending, takesTokenAt state x = true)
    (hpending : ∀ x ∈ pending, ∃ address, logical.read x = some (.heap address))
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
      LiftedOwned ((finalReturn? code).any (takesTokenAt state)) frame result resultC := by
  refine Holds.lift_finalTagged hfinal hexec h hcheck htakes (fun x hx => ?_)
    (fun x hx payload hread => ?_) hchildren
  · obtain ⟨address, hread⟩ := hpending x hx
    exact ⟨_, hread, trivial⟩
  · obtain ⟨address, hread'⟩ := hpending x hx
    rw [hread'] at hread
    cases hread

/-- `Holds.lift_finalOwned` with `Lifted`: the same tokens without the result's. -/
theorem Holds.lift_final {primitives primitives' : Primitives} {joins : JoinEnv}
    {pending : List FVarId} {code : Code .impure} {logical : Runtime.State}
    {result : ExecResult (ghostRC (model primitives))} (hfinal : Final pending code)
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {fuel : Nat} {ctx : Ctx} {state : Ownership.State} {out : Out}
    {frame : List Runtime.Value} {counted : Runtime.State}
    (h : Holds state frame [] logical counted)
    (hcheck : checkCodeWithFuel fuel ctx state code = .ok out)
    (htakes : ∀ x ∈ pending, takesTokenAt state x = true)
    (hpending : ∀ x ∈ pending, ∃ address, logical.read x = some (.heap address))
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
      Lifted frame result resultC := by
  obtain ⟨resultC, hrun, hlifted⟩ :=
    Holds.lift_finalOwned hfinal hexec h hcheck htakes hpending hchildren
  exact ⟨resultC, hrun, hlifted.lifted⟩

/-- For `Final` code that the checker accepts, from `Tracks` (`Holds` and the value invariant)
with no reuse cells and the premises of `Holds.lift_finalTagged` (variables of `pending` that hold
objects or tagged values, none of the tagged ones definite): every logical run lifts to a counted
run with the same outcome, and at a return the returned value is among the tokens at the end in
front of the frame (`LiftedOwned true`): a value whose variable takes a token is that token, and
a value of kind `scalar` or `persistent` names no counted object in the counted state at the end
(`Entry.cons_persistent`), since the `dec`s retain the uncounted objects. So the result of every
accepted body of this shape stays covered. -/
theorem Tracks.lift_finalReturned {primitives primitives' : Primitives} {joins : JoinEnv}
    {pending : List FVarId} {code : Code .impure} {logical : Runtime.State}
    {result : ExecResult (ghostRC (model primitives))} (hfinal : Final pending code)
    (hexec : Exec (ghostRC (model primitives)) joins logical code result)
    {fuel : Nat} {ctx : Ctx} {byteOrder : ByteOrder} {state : Ownership.State} {out : Out}
    {frame : List Runtime.Value} {counted : Runtime.State}
    (h : Tracks byteOrder state frame [] logical counted)
    (hcheck : checkCodeWithFuel fuel ctx state code = .ok out)
    (htakes : ∀ x ∈ pending, takesTokenAt state x = true)
    (hpending : ∀ x ∈ pending, ∃ value, logical.read x = some value ∧ value.IsObject)
    (hdefinite : ∀ x ∈ pending, ∀ payload, logical.read x = some (.tagged payload) →
      (state.get? x).any (!·.definite))
    (hchildren : ChildrenPresent counted) :
    ∃ resultC, Exec (model primitives'.withConcreteReferenceEffects) joins counted code resultC ∧
      LiftedOwned true frame result resultC := by
  obtain ⟨resultC, hrun, hlifted⟩ :=
    Holds.lift_finalTagged hfinal hexec h.toHolds hcheck htakes hpending hdefinite hchildren
  refine ⟨resultC, hrun, ?_⟩
  cases result with
  | unreachable _ => exact hlifted
  | returned value logical' =>
      obtain ⟨x, hx, hread⟩ := hfinal.read_returned hexec rfl
      rw [hx] at hlifted
      by_cases htake : takesTokenAt state x = true
      · simpa only [Option.any_some, htake] using hlifted
      · have hfalse : takesTokenAt state x = false := by simpa using htake
        simp only [Option.any_some, hfalse] at hlifted
        show Lifted (value :: frame) _ resultC
        obtain ⟨var, hget, hkind⟩ := hfinal.check_kind h.nodup hcheck htakes x hx hfalse
        have hpersistent : counted.Persistent value :=
          (h.values _ (mem_of_get? hget) value hread).noCounted hkind
        match resultC, hlifted with
        | .returned value' counted', ⟨hvalue, added, hentry⟩ =>
            have hretains := hfinal.exec_retains (hvalue ▸ hrun)
            have hpersistent' : counted'.Persistent value := fun address haddress =>
              have ⟨object, hlookup, huncounted⟩ := hpersistent address haddress
              ⟨object, hretains.uncounted address object hlookup huncounted, huncounted⟩
            exact ⟨hvalue, added, (hentry.cons_persistent hpersistent').perm List.perm_middle.symm⟩

/-! ## Trees of projections and `cases` that end in `dec`s -/

/-- An entry of `state.set x var'` is an entry of `state` or `(x, var')`. -/
theorem mem_set {state : Ownership.State} {x : FVarId} {var' : Var} {entry : FVarId × Var}
    (h : entry ∈ state.set x var') : entry ∈ state ∨ entry = (x, var') := by
  obtain ⟨entry', hmem, rfl⟩ := List.mem_map.mp h
  split
  · exact .inr rfl
  · exact .inl hmem

/-- The record `get?` finds is the record of an entry. -/
theorem exists_mem_of_get? {state : Ownership.State} {x : FVarId} {var : Var}
    (h : state.get? x = some var) : ∃ y, (y, var) ∈ state := by
  obtain ⟨entry, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨entry.1, List.mem_of_find?_eq_some hfind⟩

/-- The checker accepts `let x := y.i` by marking `y` as a pointer, which keeps its kind, and
adding `x` with a kind other than `flag`. -/
theorem letValue_of_objectProjection_kind {ctx : Ctx} {state state' : Ownership.State}
    {decl : LetDecl .impure} {index : Nat} {object : FVarId}
    (hdecl : decl.value = .oproj index object) (h : letValue ctx state decl = .ok state') :
    ∃ parent var, (var.kind == .flag) = false ∧ state.get? object = some parent ∧
      state' = (decl.fvarId, var) :: state.set object { parent with definite := true } := by
  simp only [letValue, hdecl, bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact ⟨_, _, rfl, get?_of_requireAlive ‹_›, rfl⟩)
    | (cases h; exact ⟨_, _, by unfold freshVar; split <;> rfl, get?_of_requireAlive ‹_›, rfl⟩)

/-- Setting a variable to a record whose kind is not `flag` keeps a state without `flag`
kinds. -/
theorem noFlags_set {state : Ownership.State} {x : FVarId} {var' : Var}
    (h : ∀ entry ∈ state, (entry.2.kind == .flag) = false) (hvar : (var'.kind == .flag) = false) :
    ∀ entry ∈ state.set x var', (entry.2.kind == .flag) = false := fun entry hmem => by
  rcases mem_set hmem with hmem | rfl
  · exact h entry hmem
  · exact hvar

/-- `refineAlt` keeps a state without `flag` kinds. -/
theorem noFlags_refineAlt {state : Ownership.State}
    (h : ∀ entry ∈ state, (entry.2.kind == .flag) = false) (discr : FVarId) (alt : Alt .impure) :
    ∀ entry ∈ refineAlt state discr alt, (entry.2.kind == .flag) = false := by
  unfold refineAlt
  split
  · split
    · rename_i var hget
      obtain ⟨y, hy⟩ := exists_mem_of_get? hget
      have hkind : (var.kind == .flag) = false := h _ hy
      split
      · exact noFlags_set h hkind
      · split
        · exact noFlags_set h hkind
        · exact noFlags_set h rfl
    · exact h
  · exact h
  · contradiction

/-- The variables of `vars` whose kind still holds references in the alternative `alt` of a
`cases` on `discr`: all of them, except `discr` in the alternative of a constructor without
fields, where the checker gives `discr` the kind `scalar` (`refineAlt`). -/
def keptVars (vars : List FVarId) (discr : FVarId) : Alt .impure → List FVarId
  | .ctorAlt info _ _ => if info.isRef then vars else vars.filter (· != discr)
  | _ => vars

/-- A variable of `keptVars vars discr alt` is one of `vars`. -/
theorem mem_of_mem_keptVars {vars : List FVarId} {discr x : FVarId} {alt : Alt .impure}
    (h : x ∈ keptVars vars discr alt) : x ∈ vars := by
  unfold keptVars at h
  split at h
  · split at h
    · exact h
    · exact (List.mem_filter.mp h).1
  · exact h

/-- In the alternative `alt` of a `cases` on `discr`, the variables of `keptVars vars discr alt`
keep a kind that holds references (`refineAlt`). -/
theorem takesTokenAt_refineAlt {state : Ownership.State} (hnodup : (state.map (·.1)).Nodup)
    {vars : List FVarId} (discr : FVarId) (alt : Alt .impure)
    (htakes : ∀ x ∈ vars, takesTokenAt state x = true) :
    ∀ x ∈ keptVars vars discr alt, takesTokenAt (refineAlt state discr alt) x = true := by
  intro x hx
  have hvar := htakes x (mem_of_mem_keptVars hx)
  cases alt with
  | ctorAlt info code _ =>
      simp only [keptVars] at hx
      simp only [refineAlt]
      split
      · rename_i var hget
        split
        · exact (takesTokenAt_set (by rfl) hnodup hget x).trans hvar
        · split
          · exact (takesTokenAt_set (by rfl) hnodup hget x).trans hvar
          · rename_i _ hnotRef
            simp only [hnotRef, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
              bne_iff_ne, ne_eq] at hx
            unfold takesTokenAt at hvar ⊢
            rw [get?_set_of_ne _ (Ne.symm hx.2)]
            exact hvar
      · exact hvar
  | default code => exact hvar
  | alt _ _ _ h => nomatch h

/-- A variable whose kind holds references is a variable of the state, so its name differs from
a name that no variable of the state has. -/
theorem name_ne_of_takesTokenAt {state : Ownership.State} {x : FVarId} {name : Name}
    (hfresh : ∀ entry ∈ state, entry.1.name ≠ name) (htakes : takesTokenAt state x = true) :
    x.name ≠ name := by
  unfold takesTokenAt at htakes
  cases hget : state.get? x with
  | none => simp [hget] at htakes
  | some var =>
      obtain ⟨entry, hfind, -⟩ := Option.map_eq_some_iff.mp hget
      have hb : (entry.1 == x) = true := by have := List.find?_some hfind; simpa using this
      have hkey : entry.1 = x := (fvarId_beq_iff _ _).mp hb
      rw [← hkey]
      exact hfresh entry (List.mem_of_find?_eq_some hfind)

/-- `consumeArgs` from a state without repeated variables and without `flag` kinds gives a state
without `flag` kinds in which the same variables have kinds that hold references. -/
theorem consumeArgs_kinds :
    ∀ {args : List (Arg .impure)} {state state' : Ownership.State},
      Ownership.consumeArgs state args = .ok state' → (state.map (·.1)).Nodup →
      (∀ entry ∈ state, (entry.2.kind == .flag) = false) →
      (∀ entry ∈ state', (entry.2.kind == .flag) = false) ∧
        ∀ y, takesTokenAt state' y = takesTokenAt state y
  | [], _, _, hconsume, _, hflags => by
      cases hconsume
      exact ⟨hflags, fun _ => rfl⟩
  | .fvar x :: args, state, state', hconsume, hnodup, hflags => by
      simp only [Ownership.consumeArgs, bind, Except.bind] at hconsume
      split at hconsume
      · cases hconsume
      · next middle hmiddle =>
          obtain ⟨hflags', hnodup'⟩ : (∀ entry ∈ middle, (entry.2.kind == .flag) = false) ∧
              (middle.map (·.1)).Nodup := by
            obtain ⟨var, -, ⟨-, -, rfl⟩ | ⟨var', -, -, htakes', rfl⟩⟩ := consume_eq_ok hmiddle
            · exact ⟨hflags, hnodup⟩
            · refine ⟨noFlags_set hflags ?_, by rw [keys_set]; exact hnodup⟩
              revert htakes'
              cases var'.kind <;> simp [takesToken] <;> rfl
          obtain ⟨hflags'', htakes''⟩ := consumeArgs_kinds hconsume hnodup' hflags'
          exact ⟨hflags'', fun y => (htakes'' y).trans (takesTokenAt_consume hnodup hmiddle y)⟩
  | .erased :: args, _, _, hconsume, hnodup, hflags => consumeArgs_kinds (args := args) hconsume
      hnodup hflags
  | .type _ _ :: args, _, _, hconsume, hnodup, hflags => consumeArgs_kinds (args := args)
      hconsume hnodup hflags

/-- The values of arguments whose variables have kinds that hold references own each address at
most as often as the tokens that `consumeArgs` takes for them (`argTokens`). -/
theorem ownedAddressCount_le_argTokens {primitives : Primitives} {logical : Runtime.State}
    {state : Ownership.State} (address : Address) :
    ∀ {args : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (ghostRC (model primitives)) logical args values →
      (∀ x, Arg.fvar x ∈ args → takesTokenAt state x = true) →
      ownedAddressCount address values ≤ ownedAddressCount address (argTokens logical state args)
  | _, _, .nil, _ => Nat.le_refl 0
  | .erased :: _, _ :: _, .cons .erased tail, htakes => by
      have ih := ownedAddressCount_le_argTokens address tail
        fun x hx => htakes x (List.mem_cons_of_mem _ hx)
      change Runtime.Value.ownedAddressCount address Runtime.Value.erased +
        ownedAddressCount address _ ≤ ownedAddressCount address (argTokens logical state _)
      rw [show Runtime.Value.ownedAddressCount address Runtime.Value.erased = 0 from rfl,
        Nat.zero_add]
      exact ih
  | .fvar x :: _, value :: _, .cons (.fvar read) tail, htakes => by
      have ih := ownedAddressCount_le_argTokens address tail
        fun x hx => htakes x (List.mem_cons_of_mem _ hx)
      have hread : logical.read x = some value := read
      change Runtime.Value.ownedAddressCount address value + ownedAddressCount address _ ≤ _
      simp only [argTokens, htakes x List.mem_cons_self, ↓reduceIte, hread, Option.toList,
        List.singleton_append, ownedAddressCount_cons]
      omega

/-- `ObjectsPresent state`: every object that a local of `state` points to is present, and every
object field of a constructor cell of `state` is a tagged value or a present object. Unlike
`Present`, a local may hold a scalar. -/
structure ObjectsPresent (state : Runtime.State) : Prop where
  locals : ∀ fvarId address, state.read fvarId = some (.heap address) →
    (state.heap address).isSome
  fields : ∀ address object (fields : List Runtime.Value) usizeFields scalarBytes,
    state.heap address = some object →
      object.payload = .constructor fields usizeFields scalarBytes →
        ∀ value ∈ fields, PresentValue state value

/-- `Present` gives `ObjectsPresent`. -/
theorem Present.objectsPresent {state : Runtime.State} (hpresent : Present state) :
    ObjectsPresent state :=
  ⟨fun fvarId _ hread => hpresent.locals fvarId _ hread, hpresent.fields⟩

/-- `ObjectsPresent` gives `AlivePresent` for every checker state. -/
theorem ObjectsPresent.alivePresent {counted : Runtime.State} (h : ObjectsPresent counted)
    (state : Ownership.State) : AlivePresent state counted :=
  fun x _ address hread => h.locals x address hread

/-- Writing a value that is not an absent object into a local keeps `ObjectsPresent`. -/
theorem ObjectsPresent.write {state : Runtime.State} (hpresent : ObjectsPresent state)
    (fvarId : FVarId) {value : Runtime.Value}
    (hvalue : ∀ address, value = .heap address → (state.heap address).isSome) :
    ObjectsPresent (state.write fvarId value) := by
  refine ⟨fun candidate address hread => ?_, hpresent.fields⟩
  simp only [State.read, State.write] at hread
  split at hread
  · cases hread
    exact hvalue address rfl
  · exact hpresent.locals candidate address hread

/-- A counted `inc` keeps `ObjectsPresent`. -/
theorem ObjectsPresent.increment {state state' : Runtime.State} {value : Runtime.Value}
    {count : Nat} {check persistent : Bool} (hpresent : ObjectsPresent state)
    (hincrement : Increment value count check persistent state state') :
    ObjectsPresent state' := by
  refine ⟨fun fvarId address hread => ?_, fun address object fields usizeFields scalarBytes
    hlookup hpayload value' hmem => ?_⟩
  · rw [Increment.preserves_read _ _ _ _ _ _ hincrement] at hread
    exact PresentValue.increment (value := .heap address) hincrement
      (hpresent.locals fvarId address hread)
  · obtain ⟨references, hlookup'⟩ := hincrement.countErasure.objects address object hlookup
    exact (hpresent.fields address _ fields usizeFields scalarBytes hlookup' hpayload value'
      hmem).increment hincrement

/-- Arguments whose variables hold objects evaluate, in a state with `ObjectsPresent`, to tagged
values or present objects. -/
theorem ObjectsPresent.evalArgs {primitives : Primitives} {state : Runtime.State}
    (hpresent : ObjectsPresent state) :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value},
      EvalArgs (model primitives) state arguments values →
      (∀ x, Arg.fvar x ∈ arguments → ∃ address, state.read x = some (.heap address)) →
        ∀ value ∈ values, PresentValue state value
  | _, _, .nil => fun _ _ hmem => by cases hmem
  | _, _, .cons harg htail => fun hheap value hmem => by
      cases hmem with
      | head =>
          cases harg with
          | erased => trivial
          | fvar hread =>
              have hread' : State.read _ _ = some _ := hread
              obtain ⟨address, haddress⟩ := hheap _ List.mem_cons_self
              rw [hread'] at haddress
              cases haddress
              exact hpresent.locals _ _ hread'
      | tail _ hmem =>
          exact hpresent.evalArgs htail (fun x hx => hheap x (List.mem_cons_of_mem _ hx)) value
            hmem

/-- Allocating changes no object present before. -/
theorem _root_.CertiLean.Runtime.State.allocate_isSome (state : Runtime.State)
    (object : HeapObject) {address : Address} (hsome : (state.heap address).isSome) :
    ((state.allocate object).1.heap address).isSome := by
  by_cases haddress : address = state.next
  · subst haddress
    rw [State.allocate_lookup]
    rfl
  · rwa [State.allocate_preserves_lookup _ _ _ haddress]

/-- Allocating an object whose constructor fields are present keeps `ObjectsPresent`. -/
theorem ObjectsPresent.allocate {state : Runtime.State} (hpresent : ObjectsPresent state)
    {object : HeapObject}
    (hfields : ∀ fields usizeFields scalarBytes,
      object.payload = .constructor fields usizeFields scalarBytes →
        ∀ value ∈ fields, PresentValue state value) :
    ObjectsPresent (state.allocate object).1 := by
  refine ⟨fun fvarId address hread => state.allocate_isSome object (hpresent.locals fvarId _ hread),
    fun address found fields' usizeFields scalarBytes hlookup hpayload value hmem => ?_⟩
  by_cases haddress : address = state.next
  · subst haddress
    rw [State.allocate_lookup] at hlookup
    cases hlookup
    exact (hfields _ _ _ hpayload value hmem).mono fun _ => state.allocate_isSome object
  · rw [State.allocate_preserves_lookup _ _ _ haddress] at hlookup
    exact (hpresent.fields _ _ _ _ _ hlookup hpayload value hmem).mono
      fun _ => state.allocate_isSome object

/-- Allocating an object whose synchronous children are present keeps `ChildrenPresent`. -/
theorem ChildrenPresent.allocate {state : Runtime.State} (hchildren : ChildrenPresent state)
    {object : HeapObject} {children : List Runtime.Value}
    (hsynchronous : object.payload.synchronousChildren? = some children)
    (hpresent : ∀ value ∈ children, PresentValue state value) :
    ChildrenPresent (state.allocate object).1 := by
  intro address found hlookup
  by_cases haddress : address = state.next
  · subst haddress
    rw [State.allocate_lookup] at hlookup
    cases hlookup
    exact ⟨children, hsynchronous, fun value hmem =>
      (hpresent value hmem).mono fun _ => state.allocate_isSome object⟩
  · rw [State.allocate_preserves_lookup _ _ _ haddress] at hlookup
    obtain ⟨children', hsynchronous', hpresent'⟩ := hchildren address found hlookup
    exact ⟨children', hsynchronous', fun value hmem =>
      (hpresent' value hmem).mono fun _ => state.allocate_isSome object⟩

/-- A `USize` field read from an object of the logical state is the same read from a related
counted state in which the object is present. -/
theorem Rel.usizeProjection {index : Nat} {value result : Runtime.Value}
    {logical logical' counted : Runtime.State} (hrel : Rel logical counted)
    (hprojection : USizeProjection index value logical logical' result)
    (hlive : ∀ address, value = .heap address → (counted.heap address).isSome) :
    USizeProjection index value counted counted result ∧ logical' = logical := by
  cases hprojection with
  | constructor hlookup hpayload hindex hfield =>
      obtain ⟨object, hcounted⟩ := Option.isSome_iff_exists.mp (hlive _ rfl)
      obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
      rw [hlookup] at hlogical
      cases hlogical
      exact ⟨.constructor hcounted hpayload hindex hfield, rfl⟩

/-- Replacing an object keeps every present object present. -/
theorem _root_.CertiLean.Runtime.State.replaceObject_isSome (state : Runtime.State)
    (address : Address) (replacement : HeapObject) {target : Address}
    (htarget : (state.heap target).isSome) :
    ((state.replaceObject address replacement).heap target).isSome := by
  by_cases h : target = address
  · subst h
    simp [State.replaceObject]
  · simpa [State.replaceObject, Heap.insert_other _ _ _ _ h] using htarget

/-- Replacing the constructor cell at `address` by one with the same object fields keeps
`ObjectsPresent`. -/
theorem ObjectsPresent.replaceObject {state : Runtime.State} (hpresent : ObjectsPresent state)
    {address : Address} {object replacement : HeapObject} {objectFields : List Runtime.Value}
    {usizeFields usizeFields' : List UInt64} {scalarBytes scalarBytes' : List UInt8}
    (hlookup : state.heap address = some object)
    (hpayload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (hpayload' : replacement.payload = .constructor objectFields usizeFields' scalarBytes') :
    ObjectsPresent (state.replaceObject address replacement) := by
  have hmono := fun target => state.replaceObject_isSome address replacement (target := target)
  refine ⟨fun fvarId target hread => hmono _ (hpresent.locals fvarId target hread),
    fun target object' fields usizeFields'' scalarBytes'' hlookup' hpayload'' value hmem => ?_⟩
  by_cases h : target = address
  · subst h
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hlookup'
    subst hlookup'
    rw [hpayload'] at hpayload''
    obtain ⟨rfl, -, -⟩ := Payload.constructor.inj hpayload''
    exact (hpresent.fields _ _ _ _ _ hlookup hpayload value hmem).mono hmono
  · have hold : state.heap target = some object' := by
      simpa [State.replaceObject, Heap.insert_other _ _ _ _ h] using hlookup'
    exact (hpresent.fields _ _ _ _ _ hold hpayload'' value hmem).mono hmono

/-- Replacing the object at `address` by one with the same synchronous children keeps
`ChildrenPresent`. -/
theorem ChildrenPresent.replaceObject {state : Runtime.State} (hchildren : ChildrenPresent state)
    {address : Address} {object replacement : HeapObject}
    (hlookup : state.heap address = some object)
    (hsame : replacement.payload.synchronousChildren? = object.payload.synchronousChildren?) :
    ChildrenPresent (state.replaceObject address replacement) := by
  have hmono := fun target => state.replaceObject_isSome address replacement (target := target)
  intro target object' hlookup'
  by_cases h : target = address
  · subst h
    simp only [State.replaceObject, Heap.insert_self, Option.some.injEq] at hlookup'
    subst hlookup'
    obtain ⟨children, hsynchronous, hpresent⟩ := hchildren _ _ hlookup
    exact ⟨children, hsame.trans hsynchronous, fun value hmem => (hpresent value hmem).mono hmono⟩
  · have hold : state.heap target = some object' := by
      simpa [State.replaceObject, Heap.insert_other _ _ _ _ h] using hlookup'
    obtain ⟨children, hsynchronous, hpresent⟩ := hchildren _ _ hold
    exact ⟨children, hsynchronous, fun value hmem => (hpresent value hmem).mono hmono⟩

/-- One step of a synchronous release from a state whose objects lie below `next` and that covers
`roots` and the worklist keeps the synchronous children of every object present: the count of
an object whose count is final covers no edge from another object
(`final_has_no_other_owners_of_covers`), so it is no child of an object that stays. -/
theorem _root_.CertiLean.Runtime.SynchronousReleaseStep.childrenPresent
    {roots worklist worklist' : List Runtime.Value} {state state' : Runtime.State}
    (hstep : SynchronousReleaseStep worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.Covers roots worklist)
    (hchildren : ChildrenPresent state) : ChildrenPresent state' := by
  cases hstep with
  | tagged => exact hchildren
  | uncounted => exact hchildren
  | nonfinal hlookup => exact hchildren.replaceObject hlookup rfl
  | @final object children address rest _ hlookup hfinal =>
      obtain ⟨-, hheap, -⟩ := SynchronousReleaseStep.final_has_no_other_owners_of_covers roots
        rest state address object hcovers hlookup hfinal
      intro source object' hlookup'
      have hsource : source ≠ address := by
        rintro rfl
        simp [State.eraseObject, Heap.erase_self] at hlookup'
      have hold : state.heap source = some object' := by
        simpa [State.eraseObject, Heap.erase_other _ _ _ hsource] using hlookup'
      obtain ⟨children', hchildren', hpresent⟩ := hchildren source object' hold
      refine ⟨children', hchildren', fun value hmem => (hpresent value hmem).eraseObject ?_⟩
      rintro target rfl rfl
      have := heapOwnedCount_pos_of_mem hbelow hold hchildren' hmem
      omega

/-- A synchronous release from a state whose objects lie below `next` and that covers `roots` and
the worklist keeps the synchronous children of every object present. -/
theorem _root_.CertiLean.Runtime.SynchronousRelease.childrenPresent
    {roots worklist worklist' : List Runtime.Value} {state state' : Runtime.State}
    (hrelease : SynchronousRelease worklist state worklist' state')
    (hbelow : state.HeapBelowNext) (hcovers : state.Covers roots worklist)
    (hchildren : ChildrenPresent state) : ChildrenPresent state' := by
  induction hrelease with
  | refl => exact hchildren
  | tail hstep _ ih =>
      exact ih (hstep.preserves_heapBelowNext hbelow)
        ((SynchronousRelease.tail hstep (.refl _ _)).preserves_covers hbelow hcovers)
        (hstep.childrenPresent hbelow hcovers hchildren)

/-- For `Final` code: a counted run under `Runtime.model` with the concrete `dec` that returns,
from a state whose objects lie below `next`, in which the variables of `pending` hold objects or
tagged values (`Value.IsObject`), that covers their values and `rest`, and in which every object
has present synchronous children, ends in a state in which every object has present synchronous
children: each `dec` of an object releases a covered reference
(`SynchronousRelease.childrenPresent`), and a `dec` of a tagged value is checked and changes
nothing (`ReferenceDecrement.taggedChecked`; an unchecked one has no counted step). -/
theorem Final.exec_childrenPresent {primitives' : Primitives} {joins : JoinEnv}
    {pending : List FVarId} {code : Code .impure} (hfinal : Final pending code)
    {counted counted' : Runtime.State} {value : Runtime.Value}
    (hexec : Exec (model primitives'.withConcreteReferenceEffects) joins counted code
      (.returned value counted'))
    {rest : List Runtime.Value} (hbelow : counted.HeapBelowNext)
    (hcovers : counted.Covers (pending.filterMap counted.read ++ rest) [])
    (hpending : ∀ x ∈ pending, ∃ value, counted.read x = some value ∧ value.IsObject)
    (hchildren : ChildrenPresent counted) : ChildrenPresent counted' := by
  induction hfinal generalizing counted with
  | «return» pending fvarId =>
      obtain ⟨_, -, hresult⟩ := (Exec.return_iff _ _ _ _ _).mp hexec
      injection hresult with _ hstate
      rw [hstate]
      exact hchildren
  | unreach pending type => cases (Exec.unreachable_iff _ _ _ _ _).mp hexec
  | @decrement pending fvarId check next hnext ih =>
      obtain ⟨found, mid, hread, hdecrement, hnext'⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp hexec
      obtain ⟨value, hvalue, hobject⟩ := hpending fvarId List.mem_cons_self
      have hfound : found = value := Option.some.inj (hread.symm.trans hvalue)
      subst found
      cases value with
      | scalar _ => cases hobject
      | tagged payload =>
          have hdecrement' : ReferenceDecrement (.tagged payload) 1 check false none counted mid :=
            hdecrement
          cases hdecrement' with
          | taggedChecked =>
              refine ih hnext' hbelow ?_ (fun x hx => hpending x (List.mem_cons_of_mem _ hx))
                hchildren
              intro target object references hlookup hreferences
              have h := hcovers target object references hlookup hreferences
              simpa only [List.filterMap_cons, hvalue, List.cons_append, ownedAddressCount_cons,
                Runtime.Value.ownedAddressCount, Nat.zero_add] using h
      | heap address =>
      have haddress := hvalue
      have hdecrement' : ReferenceDecrement (.heap address) 1 check false none counted mid :=
        hdecrement
      cases hdecrement' with
      | genericHeap _ hrelease =>
          have hcovers' : counted.Covers (pending.filterMap counted.read ++ rest)
              [.heap address] := by
            intro target object references hlookup hreferences
            have h := hcovers target object references hlookup hreferences
            simp only [List.filterMap_cons, haddress, List.cons_append, ownedAddressCount_cons,
              ownedAddressCount_nil] at h ⊢
            omega
          have hsame : mid.read = counted.read := funext hrelease.preserves_read
          refine ih hnext' (hrelease.preserves_heapBelowNext hbelow) ?_ ?_
            (hrelease.childrenPresent hbelow hcovers' hchildren)
          · rw [hsame]
            exact hrelease.preserves_covers hbelow hcovers'
          · intro x hx
            rw [hsame]
            exact hpending x (List.mem_cons_of_mem _ hx)

/-- A `USize` field store into an object of the logical state is a store into a related counted
state in which the object is present. -/
theorem Rel.usizeSet {index : Nat} {object value : Runtime.Value}
    {logical logical' counted : Runtime.State} (hrel : Rel logical counted)
    (hset : USizeSet object index value logical logical')
    (hlive : ∀ address, object = .heap address → (counted.heap address).isSome) :
    ∃ counted', USizeSet object index value counted counted' := by
  cases hset with
  | constructor hlookup hpayload hbase hindex =>
      obtain ⟨objectC, hcounted⟩ := Option.isSome_iff_exists.mp (hlive _ rfl)
      obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
      rw [hlookup] at hlogical
      cases hlogical
      exact ⟨_, .constructor hcounted hpayload hbase hindex⟩

/-- A scalar field read from an object of the logical state is the same read from a related
counted state in which the object is present. -/
theorem Rel.scalarProjection {order : ByteOrder} {index offset : Nat} {type : Expr}
    {value result : Runtime.Value} {logical logical' counted : Runtime.State}
    (hrel : Rel logical counted)
    (hprojection : ScalarProjection order index offset type value logical logical' result)
    (hlive : ∀ address, value = .heap address → (counted.heap address).isSome) :
    ScalarProjection order index offset type value counted counted result ∧ logical' = logical := by
  cases hprojection with
  | constructor hlookup hpayload hindex htype hbytes hbound hslice =>
      obtain ⟨object, hcounted⟩ := Option.isSome_iff_exists.mp (hlive _ rfl)
      obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
      rw [hlookup] at hlogical
      cases hlogical
      exact ⟨.constructor hcounted hpayload hindex htype hbytes hbound hslice, rfl⟩

/-- A scalar field store into an object of the logical state is a store into a related counted
state in which the object is present. -/
theorem Rel.scalarSet {order : ByteOrder} {index offset : Nat} {type : Expr}
    {object value : Runtime.Value} {logical logical' counted : Runtime.State}
    (hrel : Rel logical counted)
    (hset : ScalarSet order object index offset value type logical logical')
    (hlive : ∀ address, object = .heap address → (counted.heap address).isSome) :
    ∃ counted', ScalarSet order object index offset value type counted counted' := by
  cases hset with
  | constructor hlookup hpayload hindex htype hbytes hbound =>
      obtain ⟨objectC, hcounted⟩ := Option.isSome_iff_exists.mp (hlive _ rfl)
      obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
      rw [hlookup] at hlogical
      cases hlogical
      exact ⟨_, .constructor hcounted hpayload hindex htype hbytes hbound⟩

/-- Forgetting the slot records keeps the kinds, so `takesTokenAt`. -/
theorem takesTokenAt_forgetSlots (x : FVarId) :
    ∀ state : Ownership.State, takesTokenAt state.forgetSlots x = takesTokenAt state x
  | [] => rfl
  | (y, var) :: rest => by
      have hcons : State.forgetSlots ((y, var) :: rest) =
          (y, { var with slot? := none }) :: State.forgetSlots rest := rfl
      have ih := takesTokenAt_forgetSlots x rest
      unfold takesTokenAt at ih ⊢
      rw [hcons, get?_cons, get?_cons]
      by_cases hb : (y == x) = true
      · simp only [hb, ↓reduceIte]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- `ScalarLiteral primitives primitives' lit`: every evaluation of the literal `lit` by
`primitives` leaves the state unchanged and gives a value that is not a heap reference, and
`primitives'` gives that value from every state without changing it. -/
def ScalarLiteral (primitives primitives' : Primitives) (lit : LitValue) : Prop :=
  ∀ state state' value, primitives.literal lit state state' value →
    state' = state ∧ (∀ address, value ≠ .heap address) ∧
      ∀ other, primitives'.literal lit other other value

/-- Every literal other than a string and a natural from `smallNatBound limits` on is a
`ScalarLiteral` of two primitive sets whose literals the concrete `LiteralEvaluation limits` gives:
it leaves the state unchanged and gives a scalar or a tagged natural. -/
theorem scalarLiteral_of_evaluation {primitives primitives' : Primitives} {limits : RuntimeLimits}
    (hlogical : LiteralRefinement primitives limits)
    (hcounted : primitives'.literal = LiteralEvaluation limits) {lit : LitValue}
    (hstr : ∀ text, lit ≠ .str text)
    (hnat : ∀ value, lit = .nat value → value < smallNatBound limits) :
    ScalarLiteral primitives primitives' lit := by
  intro state state' value hevaluation
  rw [hcounted]
  cases hlogical _ _ _ _ hevaluation with
  | natImmediate hsmall => exact ⟨rfl, (fun _ h => nomatch h), fun _ => .natImmediate hsmall⟩
  | natMPZ hlarge => exact absurd (hnat _ rfl) (Nat.not_lt_of_ge hlarge)
  | string => exact absurd rfl (hstr _)
  | uint8 => exact ⟨rfl, (fun _ h => nomatch h), fun _ => .uint8⟩
  | uint16 => exact ⟨rfl, (fun _ h => nomatch h), fun _ => .uint16⟩
  | uint32 => exact ⟨rfl, (fun _ h => nomatch h), fun _ => .uint32⟩
  | uint64 => exact ⟨rfl, (fun _ h => nomatch h), fun _ => .uint64⟩
  | usize => exact ⟨rfl, (fun _ h => nomatch h), fun _ => .usize⟩

/-- `ConcreteUnbox primitives primitives'`: `primitives` unboxes only as the concrete
`UnboxEvaluation` at its byte order, and `primitives'` unboxes at least so. -/
def ConcreteUnbox (primitives primitives' : Primitives) : Prop :=
  (∀ type input state state' result, primitives.unbox type input state state' result →
    UnboxEvaluation primitives.byteOrder type input state state' result) ∧
  ∀ type input state state' result,
    UnboxEvaluation primitives.byteOrder type input state state' result →
      primitives'.unbox type input state state' result

/-- An unboxing of the logical state is one of a related counted state in which the input object
is present; it changes neither state and gives a value that is not a heap reference. -/
theorem Rel.unbox {order : ByteOrder} {type : Expr} {value result : Runtime.Value}
    {logical logical' counted : Runtime.State} (hrel : Rel logical counted)
    (hunbox : UnboxEvaluation order type value logical logical' result)
    (hlive : ∀ address, value = .heap address → (counted.heap address).isSome) :
    UnboxEvaluation order type value counted counted result ∧ logical' = logical ∧
      ∀ address, result ≠ .heap address := by
  have hobject : ∀ {address object}, (counted.heap address).isSome →
      logical.heap address = some object →
      ∃ object', counted.heap address = some object' ∧ object'.header.tag = object.header.tag ∧
        object'.payload = object.payload := fun hsome hlookup => by
    obtain ⟨object', hcounted⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨references, hlogical⟩ := hrel.erasure.objects _ _ hcounted
    rw [hlookup] at hlogical
    cases hlogical
    exact ⟨object', hcounted, rfl, rfl⟩
  cases hunbox with
  | uint8 => exact ⟨.uint8, rfl, fun _ h => nomatch h⟩
  | uint16 => exact ⟨.uint16, rfl, fun _ h => nomatch h⟩
  | uint32 => exact ⟨.uint32, rfl, fun _ h => nomatch h⟩
  | uint64 hlookup htag hpayload hbytes =>
      obtain ⟨_, hcounted, htag', hpayload'⟩ := hobject (hlive _ rfl) hlookup
      exact ⟨.uint64 hcounted (htag'.trans htag) (hpayload'.trans hpayload) hbytes, rfl,
        fun _ h => nomatch h⟩
  | usize hlookup htag hpayload =>
      obtain ⟨_, hcounted, htag', hpayload'⟩ := hobject (hlive _ rfl) hlookup
      exact ⟨.usize hcounted (htag'.trans htag) (hpayload'.trans hpayload), rfl,
        fun _ h => nomatch h⟩
  | float hlookup htag hpayload hbytes =>
      obtain ⟨_, hcounted, htag', hpayload'⟩ := hobject (hlive _ rfl) hlookup
      exact ⟨.float hcounted (htag'.trans htag) (hpayload'.trans hpayload) hbytes, rfl,
        fun _ h => nomatch h⟩
  | float32 hlookup htag hpayload hbytes =>
      obtain ⟨_, hcounted, htag', hpayload'⟩ := hobject (hlive _ rfl) hlookup
      exact ⟨.float32 hcounted (htag'.trans htag) (hpayload'.trans hpayload) hbytes, rfl,
        fun _ h => nomatch h⟩

/-- The checker's `let x := unbox y` and `let x := box y`: `x` is added with the record of its
type. -/
theorem letValue_of_boxing {ctx : Ctx} {state state' : Ownership.State} {decl : LetDecl .impure}
    {object : FVarId} (hdecl : decl.value = .unbox object ∨ ∃ type, decl.value = .box type object)
    (h : letValue ctx state decl = .ok state') :
    state' = (decl.fvarId, freshVar decl.type) :: state := by
  rcases hdecl with hdecl | ⟨type, hdecl⟩ <;>
  simp only [letValue, hdecl, bind, Except.bind] at h <;>
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

/-- `ConcreteBox primitives primitives'`: `primitives` boxes only as the concrete `BoxEvaluation`
at its byte order, and `primitives'` boxes at least so. -/
def ConcreteBox (primitives primitives' : Primitives) : Prop :=
  (∀ type input state state' result, primitives.box type input state state' result →
    BoxEvaluation primitives.byteOrder type input state state' result) ∧
  ∀ type input state state' result,
    BoxEvaluation primitives.byteOrder type input state state' result →
      primitives'.box type input state state' result

/-- A boxing of the logical state is one of a related counted state: a box of `UInt8`, `UInt16` or
`UInt32` changes neither state and gives a value that is not a heap reference; any other box
allocates in both states the same object, with count one, no synchronous children and no object
fields, and gives the new address. -/
theorem Rel.box {order : ByteOrder} {type : Expr} {value result : Runtime.Value}
    {logical logical' counted : Runtime.State} (hrel : Rel logical counted)
    (hbox : BoxEvaluation order type value logical logical' result) :
    (logical' = logical ∧ (∀ address, result ≠ .heap address) ∧
        BoxEvaluation order type value counted counted result) ∨
      ∃ object : HeapObject, object.header.references.count? = some 1 ∧
        object.payload.synchronousChildren? = some [] ∧
        (∀ fields usizeFields scalarBytes,
          object.payload = .constructor fields usizeFields scalarBytes → fields = []) ∧
        logical' = (logical.allocate object).1 ∧ result = .heap counted.next ∧
        BoxEvaluation order type value counted (counted.allocate object).1
          (.heap counted.next) := by
  cases hbox with
  | uint8 => exact .inl ⟨rfl, (fun _ h => nomatch h), .uint8⟩
  | uint16 => exact .inl ⟨rfl, (fun _ h => nomatch h), .uint16⟩
  | uint32 => exact .inl ⟨rfl, (fun _ h => nomatch h), .uint32⟩
  | uint64 => exact .inr ⟨_, rfl, rfl, fun _ _ _ h => by injection h with h; exact h.symm, rfl,
      by rw [hrel.next]; rfl, .uint64⟩
  | usize => exact .inr ⟨_, rfl, rfl, fun _ _ _ h => by injection h with h; exact h.symm, rfl,
      by rw [hrel.next]; rfl, .usize⟩
  | float => exact .inr ⟨_, rfl, rfl, fun _ _ _ h => by injection h with h; exact h.symm, rfl,
      by rw [hrel.next]; rfl, .float⟩
  | float32 => exact .inr ⟨_, rfl, rfl, fun _ _ _ h => by injection h with h; exact h.symm, rfl,
      by rw [hrel.next]; rfl, .float32⟩

/-- `ConcretePap globals primitives primitives'`: `primitives` applies partially only as the
concrete `closurePartialApply globals` (a new closure at the arity of `globals`), and `primitives'`
applies partially at least so. -/
def ConcretePap (globals : GlobalInfo) (primitives primitives' : Primitives) : Prop :=
  (∀ function fields state state' result,
    primitives.partialApply function fields state state' result →
      closurePartialApply globals function fields state state' result) ∧
  ∀ function fields state state' result,
    closurePartialApply globals function fields state state' result →
      primitives'.partialApply function fields state state' result

/-- `ConcreteCall primitives primitives' function values`: a call of `function` on `values`
under `primitives` changes no state, and from every counted state related to the logical one in
which the objects of the arguments are present, `primitives'` gives the same value, which is not
an absent object, without a change of state. Without arguments it is the read of a constant
(which the checker records as `persistent` at a reference type); a borrowed `Array` access reads
an element without a reference of its own; at other calls (for example a comparison that reads
the numbers of its arguments) the references of the owned arguments stay with the callee, which
leaves every reference count as it is. -/
def ConcreteCall (primitives primitives' : Primitives) (function : Name) (values : List Value) :
    Prop :=
  ∀ logical logical' result, primitives.call function values logical logical' result →
    logical' = logical ∧ ∀ counted, Rel logical counted →
      (∀ value ∈ values, ∀ found, value = .heap found → (counted.heap found).isSome) →
      (∀ address, result = .heap address → (counted.heap address).isSome) ∧
        primitives'.call function values counted counted result

/-- `AllocatingCall primitives primitives' function values`: a call of `function` on `values`
under `primitives` allocates a new object without children (a string, a scalar array, a number or a
constructor without fields) whose count is one and returns it, and `primitives'` allocates the same
object from every counted state. The references of the owned arguments stay with the callee. -/
def AllocatingCall (primitives primitives' : Primitives) (function : Name) (values : List Value) :
    Prop :=
  ∀ logical logical' result, primitives.call function values logical logical' result →
    ∃ object : HeapObject, object.header.references.count? = some 1 ∧
      object.payload.synchronousChildren? = some [] ∧ logical' = (logical.allocate object).1 ∧
      result = .heap logical.next ∧ ∀ counted : Runtime.State,
        primitives'.call function values counted (counted.allocate object).1 (.heap counted.next)

/-- `SharingCall primitives primitives' function values`: a call of `function` on `values` under
`primitives` changes no state and returns an object of the heap (an existing object, for example
one of the arguments or one of their fields); from every counted state related to the logical one
whose objects have their children present (`ChildrenPresent`) and in which the objects of the
arguments are present, the object is present, and `primitives'` returns the same object with one
more reference (the counted increment by one), its only change of state. The references of the
owned arguments stay with the callee, as for `ConcreteCall`. -/
def SharingCall (primitives primitives' : Primitives) (function : Name) (values : List Value) :
    Prop :=
  ∀ logical logical' result, primitives.call function values logical logical' result →
    logical' = logical ∧ ∃ address, result = .heap address ∧ ∀ counted, Rel logical counted →
      ChildrenPresent counted →
      (∀ value ∈ values, ∀ found, value = .heap found → (counted.heap found).isSome) →
      (counted.heap address).isSome ∧ ∀ counted', Increment result 1 false false counted counted' →
        primitives'.call function values counted counted' result

/-- A call that returns an existing object with one more reference: a new variable `x`, whose name
no variable of `state` has and whose kind holds one token, written with a pointer to the object in
both states after the counted increment by one, keeps `Holds`. -/
theorem Holds.share {state : Ownership.State} {frame : List Runtime.Value} {cells : List Address}
    {logical counted counted' : Runtime.State} (h : Holds state frame cells logical counted)
    {x : FVarId} {var : Var} (hfresh : ∀ entry ∈ state, entry.1.name ≠ x.name)
    (htokens : var.kind.tokens = 1) {address : Address} {check : Bool}
    (hincrement : Increment (.heap address) 1 check false counted counted') :
    Holds ((x, var) :: state) frame cells (logical.write x (.heap address))
      (counted'.write x (.heap address)) := by
  have hperm : (tokensOf logical state ++ .heap address :: frame).Perm
      (List.replicate 1 (.heap address) ++ (tokensOf logical state ++ frame)) := List.perm_middle
  have h' : Holds state (.heap address :: frame) cells logical counted' :=
    h.increment_of_le hincrement (fun _ => Nat.le_of_eq (ownedAddressCount_perm hperm))
      (fun _ hvalue => hperm.mem_iff.mp hvalue) h.nodup
  have htok : tokensOf (logical.write x (.heap address)) ((x, var) :: state) =
      .heap address :: tokensOf logical state := by
    rw [tokensOf_cons, tokensOf_write hfresh]
    simp [varTokens, State.read, State.write, htokens]
  refine ⟨⟨h'.rel.erasure.write x _, h'.rel.next⟩, h'.below, ?_, ?_, ?_⟩
  · rw [htok, List.cons_append]
    exact h'.covers.perm List.perm_middle
  · rw [htok, List.cons_append]
    exact fun found hmem => h'.live found (List.perm_middle.mem_iff.mpr hmem)
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, h.nodup⟩
    obtain ⟨entry, hentry, hx⟩ := List.mem_map.mp hmem
    exact hfresh entry hentry (congrArg FVarId.name hx)

/-- The checker's `let x := f args` of a call without arguments, of a borrowed `Array` access
(`derivedParents`), or of a call at a type that is not a reference: some arguments are consumed,
then `x` is added with a record whose kind holds no token and is not `flag`, and that records no
object field, constructor or scalar slot; the kind is `scalar` or `persistent` only for a call
without arguments or at a type that is not a reference. -/
theorem letValue_of_fap {ctx : Ctx} {state state' : Ownership.State} {decl : LetDecl .impure}
    {function : Name} {args : Array (Arg .impure)} (hdecl : decl.value = .fap function args)
    (hshape : args.isEmpty = true ∨ (derivedParents function).isSome = true ∨
      refType decl.type = none)
    (h : letValue ctx state decl = .ok state') :
    ∃ owned middle, Ownership.consumeArgs state owned = .ok middle ∧ ∃ var : Var,
      var.kind.tokens = 0 ∧ (var.kind == .flag) = false ∧ var.field? = none ∧ var.ctor? = none ∧
        var.slot? = none ∧
        (var.kind = .scalar ∨ var.kind = .persistent →
          args.isEmpty = true ∨ refType decl.type = none) ∧
        state' = (decl.fvarId, var) :: middle := by
  cases hempty : args.isEmpty
  · cases hderived : derivedParents function with
    | none =>
        have htype : refType decl.type = none := by simpa [hempty, hderived] using hshape
        obtain ⟨flags, middle, -, hcall, rfl⟩ := letValue_of_call hdecl hempty hderived h
        exact ⟨_, middle, consumeArgs_of_call hcall, _, by simp [freshVar, htype, Kind.tokens],
          by simp [freshVar, htype]; rfl, by simp [freshVar, htype], by simp [freshVar, htype],
          by simp [freshVar, htype], fun _ => Or.inr htype, rfl⟩
    | some positions =>
        simp only [letValue, hdecl, hempty, hderived, Bool.false_eq_true, ↓reduceIte, bind,
          Except.bind] at h
        repeat' split at h
        all_goals first
          | (cases h; done)
          | (cases h; exact ⟨[], _, rfl, _, rfl, rfl, rfl, rfl, rfl, by simp [*], rfl⟩)
          | (cases h; exact ⟨[], _, rfl, _, by simp [freshVar, *, Kind.tokens],
              by simp [freshVar, *]; rfl, by simp [freshVar, *], by simp [freshVar, *],
              by simp [freshVar, *], by simp [freshVar, *], rfl⟩)
  · simp only [letValue, hdecl, hempty, ↓reduceIte] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨[], _, rfl, _, rfl, rfl, rfl, rfl, rfl, by simp [*], rfl⟩)
      | (cases h; exact ⟨[], _, rfl, _, by simp [freshVar, *, Kind.tokens],
          by simp [freshVar, *]; rfl, by simp [freshVar, *], by simp [freshVar, *],
          by simp [freshVar, *], by simp [freshVar, *], rfl⟩)

/-- The checker's step at a join point that no `isShared` switch follows: in search and in
check mode the continuation is checked from the same state, under the context with the join
point, which gives every function the same borrow flags (`signature`) and checks the same
constructors at the calls (`calls`). -/
theorem checkCodeWithFuel_joinPoint {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {decl : FunDecl .impure} {next : Code .impure} {out : Out}
    (hswitch : resetSwitchOf? fuel decl next = none)
    (h : checkCodeWithFuel (fuel + 1) ctx state (.jp decl next) = .ok out) :
    ∃ ctx' out', checkCodeWithFuel fuel ctx' state next = .ok out' ∧
      signature ctx' = signature ctx ∧ ctx'.calls = ctx.calls := by
  simp only [checkCodeWithFuel, hswitch] at h
  split at h
  · cases hnext : checkCodeWithFuel fuel { ctx with joins := (decl.fvarId,
        ⟨decl.params.toList, state.map (·.1), []⟩) :: ctx.joins } state next with
    | error e => simp [hnext, bind, Except.bind] at h
    | ok o => exact ⟨_, _, hnext, rfl, rfl⟩
  · revert h
    cases ctx.entries.lookup decl.fvarId with
    | none => simp
    | some entry =>
      simp only [require, bind, Except.bind]
      repeat' split
      all_goals first
        | (intro h; exact absurd h (by simp))
        | (intro h; exact ⟨_, _, h, rfl, rfl⟩)

/-- The tokens of two checker states with the same entries up to order are the same up to
order. -/
theorem tokensOf_perm (logical : Runtime.State) {state state' : Ownership.State}
    (hperm : state'.Perm state) : (tokensOf logical state').Perm (tokensOf logical state) := by
  have hflat : ∀ state : Ownership.State,
      tokensOf logical state = state.flatMap fun entry => varTokens logical entry.1 entry.2 := by
    intro state
    induction state with
    | nil => rfl
    | cons entry rest ih => rw [List.flatMap_cons, ← ih]; rfl
  rw [hflat, hflat]
  exact hperm.flatMap_right _

/-- `Tracks` passes to a checker state with the same entries up to order. -/
theorem Tracks.perm {byteOrder : ByteOrder} {state state' : Ownership.State}
    {frame : List Runtime.Value} {cells : List Address} {logical counted : Runtime.State}
    (h : Tracks byteOrder state frame cells logical counted) (hperm : state'.Perm state) :
    Tracks byteOrder state' frame cells logical counted where
  toHolds := h.toHolds.perm ((tokensOf_perm logical hperm).append_right frame)
    ((hperm.map (·.1)).nodup_iff.mpr h.nodup)
  values := fun entry hmem value hread =>
    (h.values entry (hperm.subset hmem) value hread).mono
      (fun _ hy => (hperm.map (·.1)).symm.subset hy) (fun _ _ => rfl) h.below
      (fun _ _ => rfl) (Nat.le_refl _)

/-- A checker state without repeated variables whose variables are those of `entry`, also without
repeated variables, and whose records are those that `entry` gives them, has the entries of `entry`
up to order. -/
theorem perm_of_get? {state entry : Ownership.State} (hnodup : (state.map (·.1)).Nodup)
    (hnodupEntry : (entry.map (·.1)).Nodup)
    (hkeys : ∀ x, x ∈ state.map (·.1) ↔ x ∈ entry.map (·.1))
    (hget : ∀ pair ∈ state, entry.get? pair.1 = some pair.2) : state.Perm entry := by
  have hmem : ∀ {x : FVarId} {var : Var}, entry.get? x = some var → (x, var) ∈ entry := by
    intro x var h
    unfold State.get? at h
    obtain ⟨pair, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
    have hkey := List.find?_some hfind
    rw [beq_iff_eq] at hkey
    rw [← hkey]
    exact List.mem_of_find?_eq_some hfind
  refine (List.perm_ext_iff_of_nodup (hnodup.of_map _ fun _ _ h hab => h (congrArg Prod.fst hab))
    (hnodupEntry.of_map _ fun _ _ h hab => h (congrArg Prod.fst hab))).2 ?_
  rintro ⟨x, var⟩
  constructor
  · intro h
    exact hmem (hget _ h)
  · intro h
    obtain ⟨⟨y, other⟩, hother, hy⟩ :=
      List.mem_map.mp ((hkeys x).2 (List.mem_map.mpr ⟨_, h, rfl⟩))
    cases hy
    have h₁ := hget _ hother
    rw [get?_of_mem hnodupEntry h] at h₁
    cases h₁
    exact hother

/-- `ScalarValue primitives primitives' value`: a let value that both runtime models evaluate
without a state change to the same value, which is not a heap reference: `◾`, a literal with
`ScalarLiteral`, or `unbox y` under `ConcreteUnbox`. -/
inductive ScalarValue (primitives primitives' : Primitives) : LetValue .impure → Prop where
  | erased : ScalarValue primitives primitives' .erased
  | literal {lit : LitValue} (hlit : ScalarLiteral primitives primitives' lit) :
      ScalarValue primitives primitives' (.lit lit)
  | unbox {object : FVarId} (hunbox : ConcreteUnbox primitives primitives') :
      ScalarValue primitives primitives' (.unbox object)

/-- `state.Grows state'`: `state'` arises from `state` by changing counts and freeing objects
(`State.Retains`) to a state `mid` and then adding objects: `state'` has the objects of `mid` below
`mid.next` at the same addresses and a `next` at least as large. A call that changes counts, frees
objects and allocates new ones, also objects whose children are other new objects, grows the
state. -/
def _root_.CertiLean.Runtime.State.Grows (state state' : Runtime.State) : Prop :=
  ∃ mid : Runtime.State, state.Retains mid ∧ mid.next ≤ state'.next ∧
    ∀ address, address < mid.next → state'.heap address = mid.heap address

/-- A state that grows from one whose objects lie below `next` keeps its objects. -/
theorem Keeps.grows {counted counted' : Runtime.State} (hbelow : counted.HeapBelowNext)
    (h : counted.Grows counted') : Keeps counted counted' := by
  obtain ⟨mid, hretains, hnext, hheap⟩ := h
  have hbelow' : mid.HeapBelowNext := fun address object hlookup => by
    obtain ⟨object', _, hlookup', -⟩ := hretains.objects address object hlookup
    rw [hretains.next]
    exact hbelow address object' hlookup'
  exact (Keeps.retains hretains).trans (.of_below hbelow' hnext hheap)

/-- Every state grows to itself. -/
theorem _root_.CertiLean.Runtime.State.Grows.refl (state : Runtime.State) : state.Grows state :=
  ⟨state, .refl state, Nat.le_refl _, fun _ _ => rfl⟩

/-- `State.Grows` is transitive from a state whose objects lie below `next`: the counts changed
and objects freed in the second step at addresses below the first step's `mid.next` belong to
the first step's `mid`, the rest are new objects. -/
theorem _root_.CertiLean.Runtime.State.Grows.trans {state state' state'' : Runtime.State}
    (hbelow : state.HeapBelowNext) (h : state.Grows state') (h' : state'.Grows state'') :
    state.Grows state'' := by
  obtain ⟨mid, hretains, hnext, hsame⟩ := h
  obtain ⟨mid', hretains', hnext', hsame'⟩ := h'
  refine ⟨{ mid with
      heap := fun address => if address < mid.next then mid'.heap address else none },
    ⟨hretains.locals, hretains.next, fun address object'' hlookup => ?_,
      fun address object hlookup hrefs => ?_⟩,
    Nat.le_trans hnext (hretains'.next ▸ hnext'), fun address haddress => ?_⟩
  · simp only at hlookup
    split at hlookup
    · next haddress =>
        obtain ⟨object', references', hlookup', rfl⟩ := hretains'.objects address object'' hlookup
        rw [hsame address haddress] at hlookup'
        obtain ⟨object, references, hfirst, rfl⟩ := hretains.objects address object' hlookup'
        exact ⟨object, references', hfirst, by simp⟩
    · cases hlookup
  · have haddress : address < mid.next := hretains.next ▸ hbelow address object hlookup
    have hmid := hretains.uncounted address object hlookup hrefs
    simp only [haddress, ↓reduceIte]
    exact hretains'.uncounted address object ((hsame address haddress).trans hmid) hrefs
  · simp only at haddress
    simp only [haddress, ↓reduceIte]
    exact hsame' address (Nat.lt_of_lt_of_le haddress (hretains'.next ▸ hnext))

/-- A state that retains the objects of another (`State.Retains`: counts changed, objects freed)
grows from it. -/
theorem _root_.CertiLean.Runtime.State.Retains.grows {state state' : Runtime.State}
    (h : state.Retains state') : state.Grows state' :=
  ⟨state', h, Nat.le_refl _, fun _ _ => rfl⟩

/-- Replacing the object at an address from `state.next` on, an object that a run from `state`
added, keeps a state that grows from `state` growing from it: a field set of a new object. -/
theorem _root_.CertiLean.Runtime.State.Grows.replaceObject {state state' : Runtime.State}
    (h : state.Grows state') {address : Address} (habove : state.next ≤ address)
    (object : HeapObject) : state.Grows (state'.replaceObject address object) := by
  obtain ⟨mid, hretains, hnext, hsame⟩ := h
  refine ⟨mid, hretains, hnext, fun other hother => ?_⟩
  rw [← hsame other hother]
  exact Heap.insert_other _ _ _ _
    (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hretains.next ▸ hother) habove))

/-- For `Final` code that the checker accepts, from `Holds` with no reuse cells, in which the
variables of `pending` take tokens and hold objects or tagged values (`Value.IsObject`): every
counted run under `Runtime.model` with
the concrete `dec` that returns grows the counted state (`Final.exec_retains`) and keeps the
synchronous children of every object present (`Final.exec_childrenPresent`, at the variables of
the `dec`s and the other tokens that `Final.check_tokens` gives). -/
theorem Holds.exec_final {primitives' : Primitives} {joins : JoinEnv} {pending : List FVarId}
    {code : Code .impure} (hfinal : Final pending code) {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {out : Out} {frame : List Runtime.Value}
    {logical counted counted' : Runtime.State} {value : Runtime.Value}
    (h : Holds state frame [] logical counted)
    (hcheck : checkCodeWithFuel fuel ctx state code = .ok out)
    (htakes : ∀ x ∈ pending, takesTokenAt state x = true)
    (hpending : ∀ x ∈ pending, ∃ value, logical.read x = some value ∧ value.IsObject)
    (hchildren : ChildrenPresent counted)
    (hrun : Exec (model primitives'.withConcreteReferenceEffects) joins counted code
      (.returned value counted')) :
    counted.Grows counted' ∧ ChildrenPresent counted' := by
  obtain ⟨pre, hpre, hsub, extra, hperm, -⟩ := hfinal.check_tokens logical h.nodup hcheck htakes
  have hentry := h.entry
  have hread : counted.read = logical.read := funext h.rel.read
  refine ⟨(Final.exec_retains hpre hrun).grows, Final.exec_childrenPresent hpre hrun
    (rest := extra ++ frame) hentry.below ?_ (fun x hx => ?_) hchildren⟩
  · intro address object references hlookup hreferences
    have hcovers := hentry.covers address object references hlookup hreferences
    rw [hread, ← List.append_assoc, ownedAddressCount_perm (hperm.append_right frame)]
    exact hcovers
  · rw [hread]
    exact hpending x (hsub x hx)

/-- `OwningStep primitives' function values owned borrowed logical logical' result`: one
logical call of `function` on `values` from `logical` to `logical'` with the result `result`
keeps the locals (the result may be any value: an object of the heap, a scalar or a tagged
value; what a caller asks of it is the caller's premise, as `FinalTree.owningCall` asks an
object), and from every counted state `counted` related to `logical`, below its `next`, whose
objects have their children present, in which the
references `owned` that the caller gives to the callee and any other references `kept` stay
within the counts (`State.Covers`, no reuse cells) and point to present objects, as do the
objects among the arguments `values`, and in which the arguments `borrowed` that the callee
borrows descend from `kept` or from a persistent value (`Backs`: the caller keeps them alive),
`primitives'` has an outcome `counted'` that grows `counted` (`State.Grows`: counts change,
objects are freed and new objects are added), is related to `logical'` and lies below its
`next`, in which the result and `kept` stay within the counts and point to present objects and
the objects keep their children present. The callee may decrement or free what it owns (then a
local of the caller that pointed to a freed object points to an absent one), keep it in the
result or in new objects, or add references to existing objects, as long as `kept` stays
covered. -/
abbrev OwningStep (primitives' : Primitives) (function : Name)
    (values owned borrowed : List Value) (logical logical' : Runtime.State) (result : Value) :
    Prop :=
  logical'.locals = logical.locals ∧
    ∀ (kept : List Value) (counted : Runtime.State),
      Rel logical counted → counted.HeapBelowNext → ChildrenPresent counted →
      counted.Covers (owned ++ kept) [] →
      (∀ address, Value.heap address ∈ owned ++ kept → (counted.heap address).isSome) →
      (∀ value ∈ values, ∀ address, value = .heap address → (counted.heap address).isSome) →
      (∀ value ∈ borrowed, Backs counted kept value) →
      ∃ counted', primitives'.call function values counted counted' result ∧
        counted.Grows counted' ∧ Rel logical' counted' ∧ counted'.HeapBelowNext ∧
        counted'.Covers (result :: kept) [] ∧
        (∀ address, Value.heap address ∈ result :: kept → (counted'.heap address).isSome) ∧
        ChildrenPresent counted'

/-- `DerivedCall primitives function positions values`: every call of `function` on `values`
under `primitives` returns a value that, in every counted state related to the logical one, is
persistent or descends (`Descends`) from the object of one of the values at `positions`, as a
borrowed `Array` access returns an element of the array at one of its `derivedParents`
positions. -/
def DerivedCall (primitives : Primitives) (function : Name) (positions : List Nat)
    (values : List Value) : Prop :=
  ∀ logical logical' result, primitives.call function values logical logical' result →
    ∀ counted, Rel logical counted → counted.Persistent result ∨
      ∃ position ∈ positions, ∃ address, values[position]? = some (.heap address) ∧
        Descends counted (.heap address) result

/-- `OwningCallFrom primitives primitives' function values owned borrowed logical`: every call of
`function` on `values` under `primitives` from the state `logical` is an `OwningStep` (the
callee's ownership contract at one caller state). -/
def OwningCallFrom (primitives primitives' : Primitives) (function : Name)
    (values owned borrowed : List Value) (logical : Runtime.State) : Prop :=
  ∀ logical' result, primitives.call function values logical logical' result →
    OwningStep primitives' function values owned borrowed logical logical' result

/-- `OwningCall primitives primitives' function values owned borrowed`: every call of
`function` on `values` under `primitives` is an `OwningStep` (the callee's ownership contract,
per call): `OwningCallFrom` at every caller state. -/
def OwningCall (primitives primitives' : Primitives) (function : Name)
    (values owned borrowed : List Value) : Prop :=
  ∀ logical, OwningCallFrom primitives primitives' function values owned borrowed logical

/-- `primitives` whose calls, of every name, are the applications of the closure `closure`
(`Primitives.applyClosure`): the call relation at which the contract of a closure application is
stated. -/
def _root_.CertiLean.Runtime.Primitives.applyAt (primitives : Primitives) (closure : Value) :
    Primitives :=
  { primitives with call := fun _ => primitives.applyClosure closure }

/-- `OwningApply primitives primitives' closure values`: every application of `closure` to
`values` under `primitives` is an `OwningStep` of the applications under `primitives'` that
consumes the closure and every argument and borrows nothing (`OwningCall` of
`Primitives.applyAt`), as `lean_apply_n` takes the reference of the closure and of each
argument. -/
def OwningApply (primitives primitives' : Primitives) (closure : Runtime.Value)
    (values : List Runtime.Value) : Prop :=
  OwningCall (primitives.applyAt closure) (primitives'.applyAt closure) .anonymous values
    (closure :: values) []

/-- `CtorsAt ctors state values`: each value that the zip of `values` with `ctors` pairs with a
constructor `info` at a reference layout (`CtorInfo.isRef`) is a cell of `info` in `state`
(`CtorAt`): the values of the arguments of a call, by position, against the constructors assumed
of the callee's parameters. With no constructor it always holds (`ctorsAt_nil`). -/
def CtorsAt (ctors : List (Option CtorInfo)) (state : Runtime.State)
    (values : List Runtime.Value) : Prop :=
  ∀ value info, (value, some info) ∈ values.zip ctors → info.isRef = true →
    CtorAt state info value

/-- `CtorsAt` holds when no constructor is assumed. -/
theorem ctorsAt_nil (state : Runtime.State) (values : List Runtime.Value) :
    CtorsAt [] state values := by
  intro value info hmem
  simp at hmem

/-- `FinalTree primitives primitives' signs fits jumps names vars code`: `code` is a tree of
`let x := y.i`,
`let x := v` of a `ScalarValue primitives primitives' v` (`◾`, a literal with `ScalarLiteral`, or
`unbox y` under `ConcreteUnbox`) at a type that is not a reference (`refType` is `none`),
`let x := box y` under `ConcreteBox` at a reference type (`x` does not join `vars`),
`let x := pap f args` under `ConcretePap` whose variable arguments are variables of `vars` (then `x`
joins `vars`), `let x := f args` under `ConcreteCall` of a call without arguments, of a borrowed
`Array` access (`derivedParents`, at a reference type also under `DerivedCall`) or of a call at a
type that is not a reference (without arguments or at a type that is not a reference, where the
checker records the result as `persistent` or `scalar`, every call of `f` under `primitives'`
returns a persistent value),
`let x := f args` under `AllocatingCall` or `SharingCall` of a call with arguments at a reference
type (then `x` joins `vars`) or under `ConcreteCall` when its value is never a heap reference,
`let x := f args` of a call with arguments of a function `f` with the borrow flags `flags` in
`signs` under `OwningCallFrom` at the values of its arguments at the owned and at the borrowed
positions of `flags`, from every caller state in which the values of its arguments are cells of the
constructors `fits f` (`CtorsAt`, by position; `fits` gives `[]` where nothing is assumed), also in
a tree with jumps (a lift relates `signs` to the checker's `signature` and `fits` to the
constructors that the checker checks at the calls); from such a state, at a reference type its
results are objects
(`Value.IsObject`), tagged values only
at the type `tobj`, and `x` joins `vars`; at a type that is not a reference its results are not
heap references,
`let x := f args` of an application of a closure `f` under `OwningApply` at the value of `f` and
of the arguments, with the same results as such a call, in a tree whose `signs` names a function,
`let x := c args` of a constructor without fields (`CtorInfo.isRef` is `false`) or of a constructor
with fields at a reference type whose variable arguments are variables of `vars` (then `x` joins
`vars`), `let x := uproj[i] y` at a type that is not a reference, `let x := sproj[i, offset] y` at a
type that is not a reference, `uset x[i] := y`, `sset x[i, offset] : type := y`, `inc x n c` that is
not persistent of a variable `x` of `vars`, `jp` whose continuation is no `isShared` switch when
`jumps` is `false` (the tree has no `jmp`, so the join point is never entered), `jmp k args` when
`jumps` is `true` (a jump to a join point of the context), and `cases`, whose leaves are `Final`
bodies (`dec`s of variables of `vars`, then `return` or `unreachable`). No `let` binds a name of
`names`, and below a `let` its name is one of `names`; in an alternative of a `cases`, `vars`
becomes `keptVars`. The `sproj` and `sset` nodes need the same byte order in `primitives` and
`primitives'`, the scalar
`let` nodes `ScalarValue`, the `box` nodes `ConcreteBox`, the `pap` nodes `ConcretePap`, the
call nodes `ConcreteCall`, `AllocatingCall`, `SharingCall` or `OwningCallFrom`, the closure
applications `OwningApply`; the other nodes do not depend on the primitive sets. -/
inductive FinalTree (primitives primitives' : Primitives) (signs : Name → Option (List Bool))
    (fits : Name → List (Option CtorInfo)) (jumps : Bool) :
    List Name → List FVarId → Code .impure → Prop where
  | final {names : List Name} {vars pending : List FVarId} {code : Code .impure}
      (hfinal : Final pending code) (hpending : ∀ x ∈ pending, x ∈ vars) :
      FinalTree primitives primitives' signs fits jumps names vars code
  | objectProjection {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {index : Nat} {object : FVarId} {next : Code .impure}
      (hdecl : decl.value = .oproj index object) (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | cases {names : List Name} {vars : List FVarId} {cases : Cases .impure}
      (halts : ∀ alt ∈ cases.alts.toList,
        FinalTree primitives primitives' signs fits jumps names (keptVars vars cases.discr alt)
          alt.getCode) :
      FinalTree primitives primitives' signs fits jumps names vars (.cases cases)
  | letScalar {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {next : Code .impure}
      (hdecl : ScalarValue primitives primitives' decl.value) (htype : refType decl.type = none)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | increment {names : List Name} {vars : List FVarId} {x : FVarId} {count : Nat} {check : Bool}
      {next : Code .impure} (hx : x ∈ vars)
      (hnext : FinalTree primitives primitives' signs fits jumps names vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.inc x count check false next)
  | constructor {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {info : CtorInfo} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .ctor info args) (hinfo : info.isRef = true)
      (htype : (refType decl.type).isSome = true) (hargs : ∀ x, Arg.fvar x ∈ args.toList → x ∈ vars)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext :
        FinalTree primitives primitives' signs fits jumps (decl.fvarId.name :: names)
          (decl.fvarId :: vars) next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | scalarConstructor {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {info : CtorInfo} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .ctor info args) (hinfo : info.isRef = false)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | usizeProjection {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {index : Nat} {object : FVarId} {next : Code .impure}
      (hdecl : decl.value = .uproj index object) (htype : refType decl.type = none)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | usizeSet {names : List Name} {vars : List FVarId} {x y : FVarId} {index : Nat}
      {next : Code .impure}
      (hnext : FinalTree primitives primitives' signs fits jumps names vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.uset x index y next)
  | scalarProjection {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {index offset : Nat} {object : FVarId} {next : Code .impure}
      (hdecl : decl.value = .sproj index offset object) (htype : refType decl.type = none)
      (horder : primitives'.byteOrder = primitives.byteOrder) (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | scalarSet {names : List Name} {vars : List FVarId} {x y : FVarId} {index offset : Nat}
      {type : Expr} {next : Code .impure} (horder : primitives'.byteOrder = primitives.byteOrder)
      (hnext : FinalTree primitives primitives' signs fits jumps names vars next) :
      FinalTree primitives primitives' signs fits jumps names vars
        (.sset x index offset y type next)
  | box {names : List Name} {vars : List FVarId} {decl : LetDecl .impure} {type : Expr}
      {object : FVarId} {next : Code .impure} (hdecl : decl.value = .box type object)
      (htype : (refType decl.type).isSome = true) (hbox : ConcreteBox primitives primitives')
      (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | partialApplication {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {globals : GlobalInfo} {function : Name} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .pap function args) (hpap : ConcretePap globals primitives primitives')
      (hargs : ∀ x, Arg.fvar x ∈ args.toList → x ∈ vars) (hfresh : decl.fvarId.name ∉ names)
      (hnext :
        FinalTree primitives primitives' signs fits jumps (decl.fvarId.name :: names)
          (decl.fvarId :: vars) next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | call {names : List Name} {vars : List FVarId} {decl : LetDecl .impure} {function : Name}
      {args : Array (Arg .impure)} {next : Code .impure} (hdecl : decl.value = .fap function args)
      (hshape : args.isEmpty = true ∨ (derivedParents function).isSome = true ∨
        refType decl.type = none)
      (hcall : ∀ values : List Value, values.length = args.size →
        ConcreteCall primitives primitives' function values)
      (hderived : ∀ (positions : List Nat) (values : List Value),
        derivedParents function = some positions → (refType decl.type).isSome = true →
        values.length = args.size → DerivedCall primitives function positions values)
      (hpersistent : args.isEmpty = true ∨ refType decl.type = none →
        ∀ values before after value, primitives'.call function values before after value →
          after.Persistent value)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | allocatingCall {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {function : Name} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .fap function args) (hargs : args.isEmpty = false)
      (hderived : derivedParents function = none) (htype : (refType decl.type).isSome = true)
      (hcall : ∀ values : List Value, values.length = args.size →
        AllocatingCall primitives primitives' function values)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext :
        FinalTree primitives primitives' signs fits jumps (decl.fvarId.name :: names)
          (decl.fvarId :: vars) next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | taggedCall {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {function : Name} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .fap function args) (hargs : args.isEmpty = false)
      (hderived : derivedParents function = none) (htype : (refType decl.type).isSome = true)
      (hcall : ∀ values : List Value, values.length = args.size →
        ConcreteCall primitives primitives' function values)
      (htagged : ∀ values logical logical' result,
        primitives.call function values logical logical' result → ∀ address, result ≠ .heap address)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext : FinalTree primitives primitives' signs fits jumps
          (decl.fvarId.name :: names) vars next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | joinPoint {names : List Name} {vars : List FVarId} {decl : FunDecl .impure}
      {next : Code .impure} (hswitch : ∀ fuel, resetSwitchOf? fuel decl next = none)
      (hnext : FinalTree primitives primitives' signs fits jumps names vars next)
      (hjumps : jumps = false) :
      FinalTree primitives primitives' signs fits jumps names vars (.jp decl next)
  | jump {names : List Name} {vars : List FVarId} {target : FVarId} {args : Array (Arg .impure)}
      (hjumps : jumps = true) :
      FinalTree primitives primitives' signs fits jumps names vars (.jmp target args)
  | sharingCall {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {function : Name} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .fap function args) (hargs : args.isEmpty = false)
      (hderived : derivedParents function = none) (htype : (refType decl.type).isSome = true)
      (hcall : ∀ values : List Value, values.length = args.size →
        SharingCall primitives primitives' function values)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext :
        FinalTree primitives primitives' signs fits jumps (decl.fvarId.name :: names)
          (decl.fvarId :: vars) next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | owningCall {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {function : Name} {args : Array (Arg .impure)} {next : Code .impure} {flags : List Bool}
      (hdecl : decl.value = .fap function args) (hargs : args.isEmpty = false)
      (hderived : derivedParents function = none) (hsign : signs function = some flags)
      (hcall : ∀ (state : Runtime.State) (values owned borrowed : List Value),
        EvalArgs (Runtime.model primitives) state args.toList values →
        EvalArgs (Runtime.model primitives) state (callOwnedArgs flags args.toList) owned →
        EvalArgs (Runtime.model primitives) state
          (callOwnedArgs (flags.map (!·)) args.toList) borrowed →
        CtorsAt (fits function) state values →
        OwningCallFrom primitives primitives' function values owned borrowed state)
      (hresult : ∀ (state state' : Runtime.State) (values : List Value) (result : Value),
        EvalArgs (Runtime.model primitives) state args.toList values →
        CtorsAt (fits function) state values →
        primitives.call function values state state' result →
        if (refType decl.type).isSome then
          result.IsObject ∧ ∀ payload, result = .tagged payload → refType decl.type = some false
        else ∀ address, result ≠ .heap address)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext :
        FinalTree primitives primitives' signs fits jumps (decl.fvarId.name :: names)
          (if (refType decl.type).isSome then decl.fvarId :: vars else vars) next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)
  | closureApplication {names : List Name} {vars : List FVarId} {decl : LetDecl .impure}
      {f : FVarId} {args : Array (Arg .impure)} {next : Code .impure}
      (hdecl : decl.value = .fvar f args)
      (hsigned : ∃ function, (signs function).isSome = true)
      (happly : ∀ (state : Runtime.State) (closure : Value) (values : List Value),
        (Runtime.model primitives).read state f = some closure →
        EvalArgs (Runtime.model primitives) state args.toList values →
        OwningApply primitives primitives' closure values)
      (hresult : ∀ (state state' : Runtime.State) (closure : Value) (values : List Value)
        (result : Value), (Runtime.model primitives).read state f = some closure →
        EvalArgs (Runtime.model primitives) state args.toList values →
        primitives.applyClosure closure values state state' result →
        if (refType decl.type).isSome then
          result.IsObject ∧ ∀ payload, result = .tagged payload → refType decl.type = some false
        else ∀ address, result ≠ .heap address)
      (hfresh : decl.fvarId.name ∉ names)
      (hnext :
        FinalTree primitives primitives' signs fits jumps (decl.fvarId.name :: names)
          (if (refType decl.type).isSome then decl.fvarId :: vars else vars) next) :
      FinalTree primitives primitives' signs fits jumps names vars (.let decl next)

/-- The record of `x` in a checker state is its `List.lookup`. -/
theorem get?_eq_lookup (state : Ownership.State) (x : FVarId) : state.get? x = state.lookup x := by
  induction state with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨y, var⟩ := pair
    by_cases h : y = x
    · subst h; simp [State.get?, List.lookup]
    · have h' : (x == y) = false := by simp [Ne.symm h]
      simp [State.get?, List.lookup, h, h'] at ih ⊢
      exact ih

/-- Binding parameters writes the same values in the runtime model of any primitives. -/
theorem bindParams_model (primitives primitives' : Primitives) (params : List (Param .impure))
    (values : List Runtime.Value) (state : Runtime.State) :
    CertiLean.bindParams (model primitives) params values state =
      CertiLean.bindParams (model primitives') params values state := by
  induction params generalizing values state with
  | nil => cases values <;> rfl
  | cons param params ih =>
    cases values with
    | nil => rfl
    | cons value values => exact ih values _

/-- The derived `==` of slots is lawful. -/
theorem Slot.lawfulBEq : LawfulBEq Slot where
  eq_of_beq {left right} h := by
    cases left <;> cases right <;> simp_all [BEq.beq, instBEqSlot.beq]
    exact LawfulBEq.eq_of_beq (α := Name) h.2.2
  rfl {slot} := by
    cases slot <;> simp [BEq.beq, instBEqSlot.beq]
    exact _root_.beq_self_eq_true (α := Name) _

/-- The derived `==` of constructor records is lawful. -/
theorem CtorInfo.lawfulBEq : LawfulBEq CtorInfo where
  eq_of_beq {left right} h := by
    cases left; cases right; simp_all [BEq.beq, instBEqCtorInfo.beq]
    exact LawfulBEq.eq_of_beq (α := Name) h.1
  rfl {info} := by
    cases info; simp [BEq.beq, instBEqCtorInfo.beq]
    exact _root_.beq_self_eq_true (α := Name) _

attribute [local instance] Slot.lawfulBEq CtorInfo.lawfulBEq

/-- A record that the record `site` of a variable implies (`Var.implies`) holds of its value when
`site` does: kind `scalar` or `persistent` of `entry` comes from such a kind of `site`, and the
origins of its field and slot facts are among `keys'`. -/
theorem VarHolds.of_implies {byteOrder : ByteOrder} {keys keys' : List FVarId}
    {logical counted : Runtime.State} {site entry : Var} {value : Runtime.Value}
    (h : VarHolds byteOrder keys logical counted site value)
    (himplies : site.implies entry = true)
    (hkind : entry.kind = .scalar ∨ entry.kind = .persistent →
      site.kind = .scalar ∨ site.kind = .persistent)
    (hfield : ∀ origin index, entry.field? = some (origin, index) → origin ∈ keys')
    (hslot : ∀ origin slot, entry.slot? = some (origin, slot) → origin ∈ keys') :
    VarHolds byteOrder keys' logical counted entry value := by
  simp only [Var.implies, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    beq_iff_eq] at himplies
  obtain ⟨⟨⟨⟨-, hctor⟩, hfield'⟩, hslot'⟩, -⟩ := himplies
  refine ⟨fun hk => h.noCounted (hkind hk), ?_, ?_, ?_⟩
  · intro origin index hsome
    rcases hfield' with hnone | heq
    · simp [hnone] at hsome
    · exact ⟨hfield origin index hsome, (h.field origin index (heq.trans hsome)).2⟩
  · intro info hsome hisRef
    rcases hctor with hnone | heq
    · simp [hnone] at hsome
    · exact h.ctor info (heq.trans hsome) hisRef
  · intro origin slot hsome
    rcases hslot' with hnone | heq
    · simp [hnone] at hsome
    · exact ⟨hslot origin slot hsome, (h.slot origin slot (heq.trans hsome)).2⟩

/-- `Values` of the site `site` of a jump gives `Values` of `withEntry entry site`, when the
record of each variable of `site` implies its record in `entry` (`Var.implies`), an entry record
of kind `scalar` or `persistent` has a site record of such a kind, and the origins of the field
and slot facts of the entry records are variables of `site`. -/
theorem Values.withEntry {byteOrder : ByteOrder} {entry : Ownership.Entry}
    {site : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder site logical counted)
    (himplies : ∀ x var record, (x, var) ∈ site → entry.lookup x = some record →
      var.implies record = true ∧
        (record.kind = .scalar ∨ record.kind = .persistent →
          var.kind = .scalar ∨ var.kind = .persistent))
    (horigins : ∀ x var record, (x, var) ∈ site → entry.lookup x = some record →
      (∀ origin index, record.field? = some (origin, index) → origin ∈ site.map (·.1)) ∧
        (∀ origin slot, record.slot? = some (origin, slot) → origin ∈ site.map (·.1))) :
    Values byteOrder (Invariant.withEntry entry site) logical counted := by
  have hkeys : (Invariant.withEntry entry site).map (·.1) = site.map (·.1) := by
    simp [Invariant.withEntry, List.map_map, Function.comp_def]
  intro pair hpair value hread
  obtain ⟨⟨x, var⟩, hmem, rfl⟩ := List.mem_map.mp hpair
  rw [hkeys]
  have hsite := h (x, var) hmem value hread
  cases hlookup : entry.lookup x with
  | none => simpa [hlookup] using hsite
  | some record =>
    obtain ⟨himp, hkind⟩ := himplies x var record hmem hlookup
    obtain ⟨hfield, hslot⟩ := horigins x var record hmem hlookup
    simpa [hlookup] using hsite.of_implies himp hkind hfield hslot

/-- What the checker compares at a jump in check mode (`checkCodeWithFuel_jump`) gives the
premise `himplies` of `Values.withEntry`: each variable of the site implies its entry record, and
an entry record of kind `scalar` or `persistent` has a site record of the same kind. -/
theorem implies_of_entryCheck {site : Ownership.State} {entry : Ownership.Entry}
    (hall : site.all (fun (x, var) => match entry.lookup x with
      | some record => (var.kind.agrees record.kind ||
          var.isBox && record.kind matches .owned _) && var.implies record
      | none => false) = true) :
    ∀ x var record, (x, var) ∈ site → entry.lookup x = some record →
      var.implies record = true ∧
        (record.kind = .scalar ∨ record.kind = .persistent →
          var.kind = .scalar ∨ var.kind = .persistent) := by
  intro x var record hmem hlookup
  have hx := List.all_eq_true.mp hall (x, var) hmem
  simp only [hlookup, Bool.and_eq_true, Bool.or_eq_true] at hx
  refine ⟨hx.2, fun hkind => ?_⟩
  rcases hkind with hkind | hkind <;> rw [hkind] at hx <;>
    rcases hx.1 with hagrees | ⟨-, hmatch⟩
  all_goals first
    | (simp at hmatch)
    | (revert hagrees; cases var.kind <;> simp [Kind.agrees] <;> rfl)

/-- Binding parameters whose names no variable of `state` has keeps `Values`: the variables keep
their values and the objects stay. -/
theorem Values.bindParams {byteOrder : ByteOrder} {state : Ownership.State}
    {primitives primitives' : Primitives} :
    ∀ {params : List (Param .impure)} {values : List Runtime.Value}
      {logical counted bound countedBound : Runtime.State},
      Values byteOrder state logical counted → counted.HeapBelowNext →
      (∀ entry ∈ state, ∀ param ∈ params, entry.1.name ≠ param.fvarId.name) →
      CertiLean.bindParams (model primitives) params values logical = some bound →
      CertiLean.bindParams (model primitives') params values counted = some countedBound →
      Values byteOrder state bound countedBound
  | [], [], _, _, _, _, h, _, _, hbind, hcounted => by
      cases hbind; cases hcounted; exact h
  | param :: params, value :: values, logical, counted, _, _, h, hbelow, hfresh, hbind,
      hcounted => by
      have hname : ∀ entry ∈ state, entry.1.name ≠ param.fvarId.name :=
        fun entry hmem => hfresh entry hmem param (List.mem_cons_self ..)
      have hwrite : Values byteOrder state (logical.write param.fvarId value)
          (counted.write param.fvarId value) := by
        intro entry hmem value' hread
        rw [State.read_write_of_name_ne _ _ _ _ (hname entry hmem)] at hread
        refine (h entry hmem value' hread).mono (fun y hy => hy) (fun y hy => ?_) hbelow
          (fun _ _ => rfl) (Nat.le_refl _)
        obtain ⟨entry', hentry', rfl⟩ := List.mem_map.mp hy
        exact State.read_write_of_name_ne _ _ _ _ (hname entry' hentry')
      exact Values.bindParams hwrite hbelow
        (fun entry hmem other hother => hfresh entry hmem other (List.mem_cons_of_mem _ hother))
        hbind hcounted
  | [], _ :: _, _, _, _, _, _, _, _, hbind, _ => by cases hbind
  | _ :: _, [], _, _, _, _, _, _, _, hbind, _ => by cases hbind

/-- `Values` keeps the variables of `state` for which `p` holds, when the origins of their field
and slot facts are among them. -/
theorem Values.filter {byteOrder : ByteOrder} {state : Ownership.State}
    {logical counted : Runtime.State} (h : Values byteOrder state logical counted)
    (p : FVarId × Var → Bool)
    (horigins : ∀ entry ∈ state.filter p,
      (∀ origin index, entry.2.field? = some (origin, index) →
        origin ∈ (state.filter p).map (·.1)) ∧
      (∀ origin slot, entry.2.slot? = some (origin, slot) →
        origin ∈ (state.filter p).map (·.1))) :
    Values byteOrder (state.filter p) logical counted := by
  intro entry hmem value hread
  have hholds := h entry (List.mem_filter.mp hmem).1 value hread
  obtain ⟨hfield, hslot⟩ := horigins entry hmem
  exact ⟨hholds.noCounted,
    fun origin index hsome => ⟨hfield origin index hsome, (hholds.field origin index hsome).2⟩,
    hholds.ctor,
    fun origin slot hsome => ⟨hslot origin slot hsome, (hholds.slot origin slot hsome).2⟩⟩

/-- The origins of the field and slot facts of the records of the entry state of `join` are
variables in scope at the join point. -/
def EntryOrigins (join : Join) : Prop :=
  ∀ pair ∈ join.entry, (∀ origin index, pair.2.field? = some (origin, index) →
      origin ∈ join.domain) ∧
    (∀ origin slot, pair.2.slot? = some (origin, slot) → origin ∈ join.domain)

/-- The variables of the visible part of the site of a jump to `join` (after `transfer` and
`normalize`) are the variables of the site in the domain of `join`. -/
theorem mem_visible {state state' : Ownership.State} {pairs : List (Var × Arg .impure)}
    {join : Join} (htransfer : Ownership.transfer state pairs = .ok state') (x : FVarId) :
    x ∈ ((Ownership.normalize state').filter fun entry => join.domain.contains entry.1).map (·.1) ↔
      x ∈ join.domain ∧ x ∈ state.map (·.1) := by
  rw [← keys_consumeArgs (consumeArgs_of_transfer htransfer), ← keys_normalize state']
  constructor
  · intro hx
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hmem, hdomain⟩ := List.mem_filter.mp hpair
    exact ⟨by simpa using hdomain, List.mem_map_of_mem hmem⟩
  · rintro ⟨hdomain, hx⟩
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hpair, by simpa using hdomain⟩)

/-- `jmp target args` in check mode from a state with `Values`: the visible part of the site,
with the records of the entry state of `join`, has `Values`, when the origins of the facts of the
entry records are in the domain of `join` (`EntryOrigins`) and the variables of the domain are
variables of the site. -/
theorem Values.jump_site {byteOrder : ByteOrder} {fuel : Nat} {ctx : Ctx}
    {state : Ownership.State} {logical counted : Runtime.State} {target : FVarId}
    {args : Array (Arg .impure)} {out : Out} {join : Join} {state' : Ownership.State}
    (h : Values byteOrder state logical counted)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (htransfer : Ownership.transfer state ((entryParams join args.toList).zip args.toList) =
      .ok state')
    (horigins : EntryOrigins join) (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1)) :
    Values byteOrder (Invariant.withEntry join.entry ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1)) logical counted := by
  obtain ⟨join', state'', hjoin', htransfer', -, hall, -⟩ := checkCodeWithFuel_jump hcheck hsearch
  rw [hjoin] at hjoin'
  cases hjoin'
  rw [htransfer] at htransfer'
  cases htransfer'
  have himplies := implies_of_entryCheck hall
  have hnorm := (h.transfer htransfer).normalize
  have hvisible : ∀ x ∈ join.domain, x ∈ ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1).map (·.1) :=
    fun x hx => (mem_visible htransfer x).2 ⟨hx, hscope x hx⟩
  intro pair hpair value hread
  obtain ⟨⟨x, var⟩, hmem, rfl⟩ := List.mem_map.mp hpair
  rw [show (Invariant.withEntry join.entry ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1)).map (·.1) = ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1).map (·.1) by
    simp [Invariant.withEntry, List.map_map, Function.comp_def]]
  have hsite := hnorm (x, var) (List.mem_filter.mp hmem).1 value hread
  have hx := List.all_eq_true.mp hall (x, var) hmem
  cases hlookup : join.entry.lookup x with
  | none => simp [hlookup] at hx
  | some record =>
    obtain ⟨himp, hkind⟩ := himplies x var record hmem hlookup
    obtain ⟨hfield, hslot⟩ := horigins (x, record)
      (mem_of_get? ((get?_eq_lookup _ _).trans hlookup))
    simpa [hlookup] using hsite.of_implies himp hkind
      (fun origin index hf => hvisible _ (hfield origin index hf))
      (fun origin slot hs => hvisible _ (hslot origin slot hs))

/-- `jmp target args` in check mode from a state with `Values`, followed by the binding of the
parameters of `join`: `Values` holds for the parameter records in front of the visible site with
the entry records, when the parameter records hold of their values. -/
theorem Values.jump_entry {primitives primitives' : Primitives} {byteOrder : ByteOrder}
    {fuel : Nat} {ctx : Ctx} {state state' : Ownership.State}
    {logical counted bound countedBound : Runtime.State} {target : FVarId}
    {args : Array (Arg .impure)} {out : Out} {join : Join} {values : List Runtime.Value}
    (h : Values byteOrder state logical counted) (hbelow : counted.HeapBelowNext)
    (hcheck : checkCodeWithFuel (fuel + 1) ctx state (.jmp target args) = .ok out)
    (hsearch : ctx.search = false) (hjoin : ctx.joins.lookup target = some join)
    (htransfer : Ownership.transfer state ((entryParams join args.toList).zip args.toList) =
      .ok state')
    (horigins : EntryOrigins join) (hscope : ∀ x ∈ join.domain, x ∈ state.map (·.1))
    (hfresh : ∀ entry ∈ state, ∀ param ∈ join.params, entry.1.name ≠ param.fvarId.name)
    (hbind : CertiLean.bindParams (model primitives) join.params values logical = some bound)
    (hcounted : CertiLean.bindParams (model primitives') join.params values counted =
      some countedBound)
    (hparams : ∀ entry ∈ paramRecords join.params (entryParams join args.toList), ∀ value,
      bound.read entry.1 = some value →
      VarHolds byteOrder ((paramRecords join.params (entryParams join args.toList) ++
        Invariant.withEntry join.entry ((Ownership.normalize state').filter fun entry =>
          join.domain.contains entry.1)).map (·.1)) bound countedBound entry.2 value) :
    Values byteOrder (paramRecords join.params (entryParams join args.toList) ++
      Invariant.withEntry join.entry ((Ownership.normalize state').filter fun entry =>
        join.domain.contains entry.1)) bound countedBound := by
  have hsite := Values.jump_site h hcheck hsearch hjoin htransfer horigins hscope
  have hkeys : state'.map (·.1) = state.map (·.1) :=
    keys_consumeArgs (consumeArgs_of_transfer htransfer)
  have hfresh' : ∀ entry ∈ Invariant.withEntry join.entry ((Ownership.normalize state').filter
      fun entry => join.domain.contains entry.1), ∀ param ∈ join.params,
      entry.1.name ≠ param.fvarId.name := by
    intro entry hmem param hparam
    obtain ⟨⟨x, var⟩, hsite, rfl⟩ := List.mem_map.mp hmem
    have hin : x ∈ state.map (·.1) := by
      rw [← hkeys, ← keys_normalize state']
      exact List.mem_map_of_mem (f := (·.1)) (List.mem_filter.mp hsite).1
    obtain ⟨entry', hentry', hx⟩ := List.mem_map.mp hin
    rw [← hx]
    exact hfresh entry' hentry' param hparam
  have hbound := Values.bindParams (primitives := primitives) (primitives' := primitives') hsite
    hbelow hfresh' hbind hcounted
  intro entry hmem value hread
  rcases List.mem_append.mp hmem with hparam | hentry
  · exact hparams entry hparam value hread
  · have hv := hbound entry hentry value hread
    have hk : ∀ y ∈ (Invariant.withEntry join.entry ((Ownership.normalize state').filter
        fun entry => join.domain.contains entry.1)).map (·.1),
        y ∈ (paramRecords join.params (entryParams join args.toList) ++
          Invariant.withEntry join.entry ((Ownership.normalize state').filter
            fun entry => join.domain.contains entry.1)).map (·.1) := by
      intro y hy; rw [List.map_append]; exact List.mem_append_right _ hy
    exact ⟨hv.noCounted,
      fun origin index hf => ⟨hk _ (hv.field origin index hf).1, (hv.field origin index hf).2⟩,
      hv.ctor,
      fun origin slot hs => ⟨hk _ (hv.slot origin slot hs).1, (hv.slot origin slot hs).2⟩⟩

end CertiLean.Source.Ownership.Invariant
