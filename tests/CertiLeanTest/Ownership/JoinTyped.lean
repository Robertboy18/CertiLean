/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.JoinTyped
import CertiLeanTest.Ownership.EnterJoin
import CertiLeanTest.Ownership.TypedRun

/-!
# Typed calls of a program with join points

* `outer_joinFields`: `OwningCall.closedJoinFields` at `outerProgram`, the one declaration
  `outer p := jp k (q) := return q; jp k₂ (q) := return q; jmp k p`, which the checker accepts
  with `outerWitness`, over the calls of `moveLogical` that return the one argument they own (an
  object), under primitives that keep the locals, the kinds and `FieldsObjects`, from the
  caller states of `FieldsObjects` at values that fit the parameter of `outer`: `joinShape` and
  `checkedCalls` accept the body (by `decide`), so every closed call meets `OwningCall` and
  returns a value of the kind of its function (`KindResults`). Unlike `outer_closedJoinTyped`, no
  body run is followed by hand: the calls and the run come from `checkedCalls`, and the body
  premise asks only the jump facts of `k` and `k₂` and the `cases` after them (none).
* An `example` of it at the primitives of the source model (`prims_keepsLocals`,
  `prims_fitsKinds`, `prims_keepsFields`): a closed call of `outer` at one heap reference from a
  state of `FieldsObjects` returns an object.
-/

namespace CertiLeanTest.Ownership.JoinTyped

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.JumpOwned CertiLeanTest.Ownership.JoinTree
open CertiLeanTest.Ownership.EnterJoin

/-- `OwningCall.closedJoinFields` at `outerProgram` with `outerWitness`, over the calls of
`moveLogical` that return the one argument they own (an object), under primitives that keep
the locals, the kinds and `FieldsObjects`, at the precondition `ArgsFit`: every closed call of the
program from a caller state of `FieldsObjects` meets `OwningCall` against the counted calls of
`moveCounted` closed over it and returns a value of the kind of its function (`KindResults`, at
no scalar result and `tagged := fun _ => true`: an object, as `outer` returns its parameter of type
`tobj`). `joinShape` and `checkedCalls` accept the body `outerJump` (by
`decide`); the jump facts of `k` and `k₂` hold as in `outer_closedJoinTyped`, and the tree after
them is the jump `jmp k p`, with no `cases`. -/
theorem outer_joinFields (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
    (hprims : primitives.FitsKinds) (hfields : primitives.KeepsFields) (ok : Value → Prop)
    (hok : ∀ value, ok value → value.IsObject) (function : Name)
    (values : List Value) (htyped : ArgsFit outerProgram.decls function values) :
    OwningCall { moveLogical primitives ok with
        call := fun function values state state' result => FieldsObjects state ∧
          closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
            (moveLogical primitives ok).call Model.enter Model.leave function values state state'
            result }
      (closedCounted outerProgram.decls (moveCounted primitives)) function values (values.take 1)
      [] ∧
    ∀ state state' result, FieldsObjects state →
      closedCall (rt := ghostRC (model (moveLogical primitives ok))) outerProgram.decls
        (moveLogical primitives ok).call Model.enter Model.leave function values state state'
        result →
      KindResults { program := outerProgram, witness := outerWitness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true) function values state state' result := by
  refine OwningCall.closedJoinFields (P := outerProgram) (W := outerWitness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ _ => []) (pending := fun _ => [])
    (jumps := fun _ _ _ => True) (inv := fun _ _ => FieldsObjects)
    (pre := ArgsFit outerProgram.decls) outer_check
    (by simp [Program.names, outerProgram]) (by simp [outerProgram, outerDecl])
    (names := fun _ => [(uniqFVarId 5).name, (uniqFVarId 1).name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_ ?_ ?_ (fun _ _ _ h => h)
    (fun R _ _ _ _ _ _ _ _ _ _ _ _ _ hexec => exec_mono
      (rt := withCall (ghostRC (model (moveLogical primitives ok))) R)
      (fun _ _ _ _ _ h => ⟨h, id⟩) hexec) function values htyped
    htyped
  · intro d hd param hparam
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : param = ownedParam := by simpa [outerDecl] using hparam
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide
  · intro function values _ logical logical' result hstep
    obtain ⟨rfl, rfl, hresult⟩ := hstep
    exact move_owning primitives ok function [result] [] _ _ _ ⟨rfl, rfl, hresult⟩
  · intro function _ _ _ result _ hcall kind hkind
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hcall.2.2, fun _ _ => rfl⟩
    · cases hkind
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro function flags hsign _ values
    obtain rfl := outer_flags function flags hsign
    cases values <;> rfl
  · intro _ _ _ _ _ hcall _
    obtain ⟨rfl, rfl, hresult⟩ := hcall
    refine ⟨id, fun kind hkind => ?_⟩
    unfold callKinds at hkind
    split at hkind
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Option.some.injEq] at hkind
      subst hkind
      exact ⟨hok _ hresult, fun _ _ => rfl⟩
    · cases hkind
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    exact ⟨joinParamsOf
        (callKinds { program := outerProgram, witness := outerWitness, entries := [] }
          (fun _ => none) (fun _ => false) (fun _ => true)) [] outerJump,
      joinVarsOf
        (callKinds { program := outerProgram, witness := outerWitness, entries := [] }
          (fun _ => none) (fun _ => false) (fun _ => true))
        [(ownedParam.fvarId, ownedParam.type)] outerJump, by decide⟩
  · intro R _ d hd body hval _ _ _ _ _ _
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    exact trivial
  · intro R _ d hd body hval decl hdecl entry _ args before _
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    have hdecl' : decl = retJoin ∨ decl = retJoin₂ := by
      simpa [joinDecls, outerJump] using hdecl
    have hvalue : decl.value = .return (uniqFVarId 5) := by
      rcases hdecl' with rfl | rfl <;> rfl
    have hparams : decl.params = #[joinParam] := by
      rcases hdecl' with rfl | rfl <;> rfl
    refine ⟨fun _ _ _ _ => ⟨fun x hx => (nomatch hx), fun _ _ _ => True, ?_⟩,
      fun _ _ hmem htype => (joinParam_object (by rw [hparams] at hmem; exact hmem) htype).elim⟩
    rw [hvalue]
    simp [CasesFit]

/-- The premises of `outer_joinFields` hold at the primitives of the source model: a closed call
of `outer` at one heap reference from a state of `FieldsObjects` returns an object. -/
example (address : Address) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      outerProgram.decls (moveLogical Model.prims Value.IsObject).call Model.enter Model.leave
      `outer [.heap address] state state' result) :
    result.IsObject :=
  ((outer_joinFields Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields _
    (fun _ h => h) `outer [.heap address] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = ownedParam ∧ value = .heap address := by
        simpa [outerDecl] using hmem
      exact ⟨trivial, fun _ h => nomatch h⟩)).2 state state' result hstate h (some false)
    (by decide)).1

end CertiLeanTest.Ownership.JoinTyped
