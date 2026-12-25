/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the counted route of `certilean` on increments inside `cases` arms

The Lean 4.35 compiler gives each function below borrowed object parameters that the body
returns or stores in one arm of a `cases` on a `Bool` parameter, so the nonpersistent increments
`inc x` of the body are inside the arms, after the `cases`, not at its start. The body validator
(`BodyModule.validate`, `counted = false`) rejects them; the counted route (`Counted.certify?`)
certifies each by one kernel evaluation of `BodyModule.validateAt` at `counted = true`: it adds
`body_ready`, a `CalleeBodyReadyAt … true` (`BodyModule.validateAt_sound`), and `refines`,
stated as `EndToEnd.EntryCountedRefines` at headroom 0 (compiler IR → C refinement with the premise
`CountsReady 0` at the entry; stuck counts are accepted and the increments ask no room), and no
`total`. `pickBorrowed` returns one of two borrowed parameters, `pairWhen` stores a borrowed
parameter once or twice in a pair, and `someWhen` stores it in `some` in one arm and returns
`none` in the other. `lake exe certify --strict` exits with 0 on this module (every function is certified within the standard axioms;
the premise is reported in the claim, not rejected) and with 1 on `CertiLeanTest.Certify.Counted`,
whose record-only declarations of `CoeSelf` are not certified.
-/

namespace CertiLean.Tactic.CountedArmsTests

/-- `n` when `b` holds, else `m`. -/
def pickBorrowed (b : Bool) (n m : @& Nat) : Nat := if b then n else m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickBorrowed

/-- `refines` of the counted route is `EntryCountedRefines` at headroom 0. -/
example :
    EndToEnd.EntryCountedRefines pickBorrowed.certified.program pickBorrowed.certified.function
      pickBorrowed.certified.declaration pickBorrowed.certified.code 0 :=
  pickBorrowed.certified.refines

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLean.Tactic.CountedArmsTests.pickBorrowed.certified.total

/-- `(n, n)` when `b` holds, else `(n, 0)`. -/
def pairWhen (b : Bool) (n : @& Nat) : Nat × Nat := if b then (n, n) else (n, 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairWhen

/-- `refines` of `pairWhen` is `EntryCountedRefines` at headroom 0. -/
example :
    EndToEnd.EntryCountedRefines pairWhen.certified.program pairWhen.certified.function
      pairWhen.certified.declaration pairWhen.certified.code 0 :=
  pairWhen.certified.refines

/-- `some n` when `b` holds, else `none`. -/
def someWhen (b : Bool) (n : @& Nat) : Option Nat := if b then some n else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someWhen

/-- `refines` of `someWhen` is `EntryCountedRefines` at headroom 0. -/
example :
    EndToEnd.EntryCountedRefines someWhen.certified.program someWhen.certified.function
      someWhen.certified.declaration someWhen.certified.code 0 :=
  someWhen.certified.refines

end CertiLean.Tactic.CountedArmsTests
