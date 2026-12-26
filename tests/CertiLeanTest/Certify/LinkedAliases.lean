/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide.Linker

/-! # Runtime names and restoration across shared exports -/

/-- An unrelated declaration with the preferred name of a runtime wrapper. -/
@[noinline] def Array.toList.«_forward» (xs : Array Nat) : List Nat := [xs.size]

namespace CertiLean.Tactic.LinkedAliasesTests

open Lean Lean.Compiler.LCNF CertiLean.Tactic.Decide

@[extern "lean_array_to_list"] opaque asList {α : Type u} (xs : Array α) : List α
def pair (xs ys : Array Nat) := (xs.toList, asList ys)

/-- Read the local declaration to compare it before and after linking. -/
def localBody (name : Name) : CoreM (Decl .impure) := do
  let some body ← getLocalImpureDecl? name | throwError "no declaration of {name}"
  return body

-- Both externs call one generated wrapper, which leaves the unrelated declaration untouched.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let original ← localBody ``pair
  let other ← localBody ``Array.toList.«_forward»
  let { linked := links, unlinked := refused, .. } ← linkCalleesWith (fun _ => pure false) ``pair
  let #[one, two] ← calledNames (← localBody ``pair) | return false
  let valid := refused.isEmpty && one == two && one != other.name &&
    (← calledNames (← localBody one)) == #[``Array.toListImpl] &&
    getExportNameFor? (← getEnv) one == some `lean_array_to_list
  unlinkCallees links
  return valid && (← getLocalImpureDecl? one).isNone && (← getImpureSignature? one).isNone &&
    (getExportNameFor? (← getEnv) one).isNone &&
    (← localBody original.name) == original && (← localBody other.name) == other

@[extern "test_shared_export"] opaque first (n : Nat) : Nat
@[extern "test_other_export"] opaque middle (n : Nat) : Nat
@[extern "test_shared_export"] opaque last (n : Nat) : Nat
@[export test_shared_export] def shared (n : Nat) := n + 3
@[export test_other_export] def separate (n : Nat) := n + 5

@[noinline] def left (n : Nat) := first n
@[noinline] def right (n : Nat) := last (middle n)
def both (n : Nat) := right (left n)

-- Resolving first, middle, last revisits the first export after changing the second caller.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let l ← localBody ``left
  let r ← localBody ``right
  let { linked := links, unlinked := refused, .. } ← linkCalleesWith (fun _ => pure false) ``both
  let valid := refused.isEmpty && (← calledNames (← localBody l.name)) == #[``shared] &&
    (← calledNames (← localBody r.name)) == #[``separate, ``shared]
  unlinkCallees links
  return valid && (← localBody l.name) == l && (← localBody r.name) == r

end CertiLean.Tactic.LinkedAliasesTests
