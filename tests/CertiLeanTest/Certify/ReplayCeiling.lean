/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Preparation
import Lean.Replay

/-!
# The ceiling of one kernel check in the checks that certify repeats

certify has the kernel check the constants of the module again, from the declarations that the
module holds (`replayClosure`). `--kernel-heartbeats` is a ceiling for each of these checks too
(`replayWithin`). Lean's own `Kernel.Environment.replay` has none. Without a ceiling the two give
the same constants.
-/

set_option Elab.async false

namespace CertiLeanTest.Certify.ReplayCeiling

open Lean CertiLeanCertify

/-- `n`, by recursion: the kernel unfolds `count n` `n` times. -/
def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1

theorem small : count 10 = 10 := by decide +kernel
theorem large : count 300 = 300 := by decide +kernel

/-- The names of forty more theorems like `small`. -/
def smaller : List Name := (List.range 40).map fun i => .num ``small i

run_cmd Elab.Command.liftCoreM do
  let some value := (← getConstInfo ``small).value? (allowOpaque := true) | throwError "no proof"
  for name in smaller do
    addDecl <| .thmDecl { name, levelParams := [], type := (← getConstInfo ``small).type, value }

mutual
inductive Tree where
  | node (value : Nat) (children : Forest)
inductive Forest where
  | nil
  | cons (first : Tree) (rest : Forest)
end

mutual
def Tree.size : Tree → Nat
  | .node _ children => children.size + 1
def Forest.size : Forest → Nat
  | .nil => 0
  | .cons first rest => first.size + rest.size
end

opaque hidden : Nat := count 3

/-- Constants of every kind: inductive types of one block, functions on them, an opaque constant and
theorems with a string literal and a quotient. -/
theorem kinds : (Tree.node hidden (.cons (.node 1 .nil) .nil)).size = 2 ∧ "ab".length = 2 ∧
    Quot.lift (r := fun _ _ : Nat => False) id (fun _ _ => False.elim) (.mk _ 3) = 3 := by
  refine ⟨?_, rfl, rfl⟩
  simp [Tree.size, Forest.size]

/-- `replayClosure` on the constants of this file that `roots` depend on, over the constants of
`Init`. -/
def replays (ceiling : Nat) (roots : List Name) (change : ConstantInfo → ConstantInfo := id) :
    CoreM (Except ReplayFailure Kernel.Environment × Std.HashMap Name ConstantInfo) := do
  let base := (← importModules #[{ module := `Init }] {}).toKernelEnv
  let closure := localClosure (← getEnv) roots {}
  unless roots.all closure.contains do throwError "a root is no constant of this file"
  let changed := closure.map fun _ info => change info
  return (← replayWithin ceiling changed base, closure)

/-- The outcome of `replays`, for a message. -/
def outcome (ceiling : Nat) (roots : List Name) (change : ConstantInfo → ConstantInfo := id) :
    CoreM Unit := do
  match (← replays ceiling roots change).1 with
  | .ok _ => logInfo "checked"
  | .error failure => logInfo m!"{failure.text "it"}\ntimed out: {failure.timedOut}"

/-- info: checked -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| outcome 0 (``large :: ``kinds :: smaller)

/-- info: checked -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| outcome 200000 (``large :: ``kinds :: smaller)

-- A thousand steps are enough for each of forty checks of `count 10`, not for all of them together,
-- and not for `count 300`: each check has a count of its own.
/-- info: checked -/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| outcome 1 smaller

-- The report says that the check does not finish, not that the kernel rejects the proof.
/--
info: the kernel does not finish the check of it: while replaying declaration
'CertiLeanTest.Certify.ReplayCeiling.large._proof_1':
(kernel) deterministic timeout after 1 thousand steps, the most for one check (--kernel-heartbeats)
timed out: true
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| outcome 1 [``large]

-- Lean's `replay` and `replayWithin` add the same constants.
run_cmd Elab.Command.liftCoreM do
  let (.ok env, closure) ← replays 0 [``large, ``kinds] | throwError "the constants do not check"
  let base := (← importModules #[{ module := `Init }] {}).toKernelEnv
  let other ← base.replay closure
  unless closure.size ≥ 20 do throwError "only {closure.size} constants"
  for (name, info) in closure do
    let (some first, some second) := (env.find? name, other.find? name)
      | throwError "{name} is missing"
    unless first.type == second.type && first.type == info.type &&
        first.value? (allowOpaque := true) == second.value? (allowOpaque := true) do
      throwError "{name} differs"

-- A stored proof that is none, and a stored recursor that is not the one of its type.
/--
info: the kernel rejects it: while replaying declaration 'CertiLeanTest.Certify.ReplayCeiling.small':
(kernel) declaration type mismatch, 'CertiLeanTest.Certify.ReplayCeiling.small' has type
  True
but it is expected to have type
  Eq (CertiLeanTest.Certify.ReplayCeiling.count 10) 10
timed out: false
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| outcome 1 [``small] fun
  | .thmInfo value => .thmInfo
      (if value.name == ``small then { value with value := mkConst ``True.intro } else value)
  | info => info

/--
info: the kernel rejects it: CertiLeanTest.Certify.ReplayCeiling.Forest.rec is not what the kernel makes for its
type
timed out: false
-/
#guard_msgs in
run_cmd Elab.Command.liftCoreM <| outcome 0 [``kinds] fun
  | .recInfo value => .recInfo
      (if value.name == ``Forest.rec then { value with k := !value.k } else value)
  | info => info

end CertiLeanTest.Certify.ReplayCeiling
