/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Record
import Lean.Compiler.LCNF.EmitC
import Lean.Elab.Command
import Lean.Elab.Frontend

/-! # The compiler name recorded for a constructor index -/

namespace CertiLeanTest.CtorIdxCodeName

inductive Color where | red | blue
inductive Tree (α : Type u) where | leaf (item : α) | node (left right : Tree α)
inductive Indexed (α : Type u) : Nat → Type u where
  | nil : Indexed α 0
  | cons : α → Indexed α n → Indexed α (n + 1)
inductive Single where | only (n : Nat)

set_option genCtorIdx false in
inductive Spoof where | left | right
unsafe def Spoof.ctorIdx._impl (x : Spoof) : Nat := getObjTagNat x
@[implemented_by Spoof.ctorIdx._impl] def Spoof.ctorIdx (_ : Spoof) : Nat := 42

set_option genCtorIdx false in
inductive WrongCode where | left | right
unsafe def WrongCode.ctorIdx._impl (_ : WrongCode) : Nat := 42
@[implemented_by WrongCode.ctorIdx._impl] def WrongCode.ctorIdx (x : WrongCode) : Nat :=
  WrongCode.casesOn x 0 1

open Lean Lean.Compiler.LCNF CertiLean.Tactic.Certify

certilean_record Color.ctorIdx
check_bridge Color.ctorIdx.certified.record

theorem recorded_root : Color.ctorIdx.certified.record.declarationNames[0]? = some ``Color.ctorIdx._impl := by
  decide +kernel

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  for spec in [``Color.ctorIdx, ``Tree.ctorIdx, ``Indexed.ctorIdx] do
    let target := spec.str "_impl"
    unless codeName env spec == target && specName env target == spec &&
        certileanNamespace env target == spec ++ `certified do
      throwError "did not recognize the constructor index {spec}"
    unless (← getLocalImpureDecl? spec).isNone && (← getLocalImpureDecl? target).isSome do
      throwError "the compiler did not emit just {target}"
  for spec in [``Single.ctorIdx, ``Nat.ctorIdx, ``Spoof.ctorIdx, ``WrongCode.ctorIdx] do
    unless codeName env spec == spec && specName env (spec.str "_impl") == spec.str "_impl" do
      throwError "unexpected constructor-index redirection for {spec}"

run_cmd do
  let elaborate (source : String) := do
    unsafe enableInitializersExecution
    let some env ← Elab.runFrontend ("import Init\n" ++ source) {} "IndexPair.lean" `IndexPair
      | throwError "failed to elaborate index comparison fixture"
    return env
  let two := "inductive Sample where | first | second\n"
  let original ← elaborate two
  let rebuilt ← elaborate two
  let three ← elaborate "inductive Sample where | first | second | third\n"
  let single ← elaborate "inductive Sample where | only\n"
  let spec := `Sample.ctorIdx
  let .ok code := matchingCodeName original rebuilt spec | throwError "rebuild disagreed"
  unless code == spec.str "_impl" do throwError "wrong recording root"
  unless (matchingCodeName original three spec matches .error _) do
    throwError "accepted two definitions with different constructor alternatives"
  unless (matchingCodeName original single spec matches .error _) &&
      (matchingCodeName single original spec matches .error _) do
    throwError "accepted disagreement about whether the index is redirected"

end CertiLeanTest.CtorIdxCodeName
