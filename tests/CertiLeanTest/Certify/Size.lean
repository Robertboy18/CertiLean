/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Decision

/-!
# The size limit of certify on chains of `let`s

`Tactic.Certify.Size` measures the longest chain of `let`s of the impure LCNF bodies of a
recording (`letChain`, `longestChain?`), and `recordDeclaration` rejects a function whose
recording has a chain longer than `maxChain` (300) in the phase `R (record)` as too large. The
tests check the chains of two small functions, a straight one and one with a branch, and the limit
itself: `sum299`, a chain of 300 `let`s, is recorded, and `sum300`, a chain of 301, is rejected.
`CertiLeanTest.NodeLimit` keeps the earlier node limit, which `maxChain` and `longestChain?`
replace, word for word (`maxNodes`, `largest?`).
-/

namespace CertiLeanTest.NodeLimit.CertiLean.Tactic.Certify.Size

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The largest number of nodes of a recorded body that certify goes on with. -/
def maxNodes : Nat := 600

/-- The declaration of `recording` with the most nodes in its impure LCNF body (`Decl.size`), and
that number; the first one of them in the order of `Recording.localDeclarations`. -/
def largest? (recording : Recording) : Option (Name × Nat) :=
  recording.localDeclarations.foldl (init := none) fun best decl =>
    match best with
    | some (_, nodes) => if decl.size ≤ nodes then best else some (decl.name, decl.size)
    | none => some (decl.name, decl.size)

end CertiLeanTest.NodeLimit.CertiLean.Tactic.Certify.Size

namespace CertiLeanTest.Certify.SizeTests

/-- Two `let`s of literals and two of operations, in a row. -/
def chainTwo (x : UInt32) : UInt32 := x * 3 + 5

/-- A test of `x`, then one arm or the other. -/
def branch (x : UInt32) : UInt32 := if x = 0 then x + 1 else x * 2 + 7

set_option maxRecDepth 100000 in
/-- `x + 1 + ⋯ + 1`, 299 additions of `1` at `UInt32`: a chain of 300 `let`s. -/
def sum299 (x : UInt32) : UInt32 :=
  x + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1

set_option maxRecDepth 100000 in
/-- `x + 1 + ⋯ + 1`, 300 additions of `1` at `UInt32`: a chain of 301 `let`s. -/
def sum300 (x : UInt32) : UInt32 :=
  x + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
  + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  1 + 1 + 1 + 1 + 1 + 1 + 1

open Lean Elab Term Lean.Compiler.LCNF CertiLean.Tactic.Certify

/-- The longest chain of `let`s of the recording of `f` (`Size.longestChain?`). -/
def chainOf (f : Name) : TermElabM (Option (Name × Nat)) := do
  let (used, _) ← collectUsedDecls #[f]
  let names := #[f] ++ (used.map (·.name)).filter (· != f)
  match ← recordOf (← getMainModule) names with
  | .ok recording => return Size.longestChain? recording
  | .error message => throwError "certilean_record: {message}"

/-- info: (some (CertiLeanTest.Certify.SizeTests.chainTwo, 4)) -/
#guard_msgs in
#eval show TermElabM Unit from do logInfo s!"{← chainOf ``chainTwo}"

/-- info: (some (CertiLeanTest.Certify.SizeTests.branch, 6)) -/
#guard_msgs in
#eval show TermElabM Unit from do logInfo s!"{← chainOf ``branch}"

/-- The phase `R (record)` on `f`: its rejection, or that it is recorded. -/
def recordText (f : Name) : TermElabM Unit := do
  match ← (recordDeclaration f).run with
  | .ok _ => logInfo m!"recorded {f}"
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"

/-- info: recorded CertiLeanTest.Certify.SizeTests.sum299 -/
#guard_msgs in
#eval recordText ``sum299

/--
info: R (record): too large: the impure LCNF body of CertiLeanTest.Certify.SizeTests.sum300
has a chain of 301 `let`s, more than certify's limit of 300 (`Tactic.Certify.Size.maxChain`), so
certify starts no kernel check on it
-/
#guard_msgs (whitespace := lax) in
#eval recordText ``sum300

end CertiLeanTest.Certify.SizeTests
