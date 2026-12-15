/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.JoinCases
import CertiLeanTest.Ownership.JoinTyped

/-!
# Checked jumps of a program with join points

* `outer_joinChecked`: `OwningCall.closedJoinChecked` at `outerProgram`, the one declaration
  `outer p := jp k (q) := return q; jp k₂ (q) := return q; jmp k p`, which the checker accepts
  with `outerWitness`, at the conclusion of `outer_joinFields`: `joinShape`, `checkedCalls` at
  the tables `joinParamsOf` and `joinVarsOf` of the body, and `everyAlt` at no alternative
  accept the body (by `decide`), and no join point takes objects. Unlike `outer_joinFields`, the
  jump facts of `k` and `k₂` and the `cases` after them are not proved by hand: they come from
  the checks.
* An `example` of it at the primitives of the source model, as for `outer_joinFields`.
-/

namespace CertiLeanTest.Ownership.JoinCases

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.Call
open CertiLeanTest.Ownership.JumpOwned CertiLeanTest.Ownership.JoinTree
open CertiLeanTest.Ownership.EnterJoin

/-- `OwningCall.closedJoinChecked` at `outerProgram` with `outerWitness`, over the calls of
`moveLogical` that return the one argument they own (an object), under primitives that keep
the locals, the kinds and `FieldsObjects`, at the precondition `ArgsFit`: every closed call of the
program from a caller state of `FieldsObjects` meets `OwningCall` against the counted calls of
`moveCounted` closed over it and returns a value of the kind of its function (`KindResults`).
The checks accept the body `outerJump` (by `decide`): `checkedCalls` at the tables of the program
(`programJoinParams`, `programJoinVars`), `everyAlt` at `fun _ => false` (the body has no
`cases`); the objects of each join point are its parameters of type `obj` (`refParams`, none
here: `refParams_bodyVars` for every program). -/
theorem outer_joinChecked (primitives : Primitives) (hkeeps : primitives.KeepsLocals)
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
  refine OwningCall.closedJoinChecked (P := outerProgram) (W := outerWitness)
    (primitives := moveLogical primitives ok) (primitives' := moveCounted primitives)
    (owned := fun _ values => values.take 1) (borrowed := fun _ _ => [])
    (scalar := fun _ => false) (tagged := fun _ => true) (lets := fun _ => false)
    (calls := fun _ => none) (objects := fun _ => refParams) (pending := fun _ => [])
    (joinParams := programJoinParams
      (callKinds { program := outerProgram, witness := outerWitness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) outerProgram.decls)
    (joinVars := programJoinVars
      (callKinds { program := outerProgram, witness := outerWitness, entries := [] }
        (fun _ => none) (fun _ => false) (fun _ => true)) outerProgram.decls)
    (p := fun _ => false) (pre := ArgsFit outerProgram.decls) outer_check
    (by simp [Program.names, outerProgram]) (by simp [outerProgram, outerDecl])
    (names := fun _ => [(uniqFVarId 5).name, (uniqFVarId 1).name]) ?_ ?_
    (fun _ _ _ h => (nomatch h)) (fun _ h => absurd h Bool.false_ne_true) (fun _ _ => rfl)
    (fun _ _ h => by simp at h) ?_ ?_ ?_ ?_
    (CertiLeanTest.Ownership.TypedRun.moveLogical_keepsLocals primitives hkeeps ok)
    (CertiLeanTest.Ownership.TypedRun.moveLogical_fitsKinds primitives hprims ok)
    ⟨hfields.literal, hfields.partialApply, hfields.applyClosure, hfields.reset, hfields.reuse,
      hfields.box, hfields.unbox⟩ ?_ (fun _ _ _ _ _ h => h) ?_
    (fun _ _ _ h => absurd h Bool.false_ne_true) ?_
    (fun _ _ _ _ _ _ _ _ hx => refParams_bodyVars _ hx)
    function values htyped htyped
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
    decide
  · intro d hd body hval
    obtain rfl := List.mem_singleton.mp hd
    obtain rfl : body = outerJump := by
      injection hval with h
      exact h.symm
    decide

/-- The premises of `outer_joinChecked` hold at the primitives of the source model: a closed call
of `outer` at one heap reference from a state of `FieldsObjects` returns an object. -/
example (address : Address) (state state' : Runtime.State) (result : Value)
    (hstate : FieldsObjects state)
    (h : closedCall (rt := ghostRC (model (moveLogical Model.prims Value.IsObject)))
      outerProgram.decls (moveLogical Model.prims Value.IsObject).call Model.enter Model.leave
      `outer [.heap address] state state' result) :
    result.IsObject :=
  ((outer_joinChecked Model.prims prims_keepsLocals prims_fitsKinds prims_keepsFields _
    (fun _ h => h) `outer [.heap address] (fun d hd _ => by
      obtain rfl := List.mem_singleton.mp hd
      refine ⟨rfl, fun param value hmem => ?_⟩
      obtain ⟨rfl, rfl⟩ : param = ownedParam ∧ value = .heap address := by
        simpa [outerDecl] using hmem
      exact ⟨trivial, fun _ h => nomatch h⟩)).2 state state' result hstate h (some false)
    (by decide)).1

end CertiLeanTest.Ownership.JoinCases
