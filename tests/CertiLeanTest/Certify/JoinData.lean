/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on a body with join points that projects fields and unboxes

`pickSucc` projects and unboxes a word of a borrowed pair in each arm before a join point; the
join route with call `let`s certifies it at the inline-closure header
(`Closing.Input.CalleeEntryReady.joinDataRefine_header`, the claim `EndToEnd.ModuleCallRefinesAt`
at `Closing.Input.headerProgram`). `pickPair`, whose join point increments the projected field,
holds a reset block and certifies too.
-/

namespace CertiLean.Tactic.JoinDataTests

/-- The first or the second word of a borrowed pair, plus one. -/
def pickSucc (p : @& UInt32 × UInt32) (b : Bool) : UInt32 :=
  (if b then p.1 else p.2) + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickSucc

/--
info: pickSucc.certified.refines : EndToEnd.ModuleCallRefinesAt
  (pickSucc.certified.input.headerProgram pickSucc.certified.inline_closure)
  (pickSucc.certified.input.headerRuntime pickSucc.certified.inline_closure)
  CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
  [pickSucc.certified.declaration] pickSucc.certified.function pickSucc.certified.declaration
  pickSucc.certified.code
-/
#guard_msgs (whitespace := lax) in
#check @pickSucc.certified.refines

/-- The first or the second field of a borrowed pair, twice. -/
def pickPair (p : @& Nat × Nat) (b : Bool) : Nat × Nat :=
  let x := if b then p.1 else p.2
  (x, x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickPair

end CertiLean.Tactic.JoinDataTests
