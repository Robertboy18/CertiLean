/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the counted route of `certilean` at the inline-closure header

The function below calls a function of its own module whose body projects a field of an object
parameter (`oproj`) and increments the field without knowing whether it is persistent
(`inc x n c false`). The check of a projection asks the facts of the generated-main projection
helpers, which the profile `BodyProfile.dispatcher` of `Config.lp64` lacks, so under that profile
the counted route on the module route fails in the kernel and leaves a hole at the call
(phase G). The verdict evaluates such a body under `Config.lp64InlineClosure`
(`Module.projects`, `Counted.takesCalls`), and the counted route certifies the bodies of the
module under the profile `BodyProfile.header` (`Counted.Context.header`): it adds
`inline_closure`, the inputs and line-route readiness of the members, a
`CalleeBodyReadyAt … true` theorem for the body of every member at the header program and runtime,
and `refines`, stated as `EndToEnd.ModuleEntryCountedRefinesAt` at the header program, runtime and
projection identifiers and headroom 0 (`Closing.moduleEntryCountedRefinesAt_linked`), with
`CountsReady 0` at the entry and the calls of the module closed. The source proof
`total` follows the call into the helper and checks the projected field.

`callFirst` returns `firstOf p`, the first field of a pair of lists.
-/

namespace CertiLean.Tactic.ModuleCountedHeaderTests

/-- Two lists. -/
structure Lists where
  /-- The first list. -/
  first : List Nat
  /-- The second list. -/
  second : List Nat

/-- The first list of `p`, not inlined: its body projects the field and increments it. -/
@[noinline]
def firstOf (p : @& Lists) : List Nat := p.first

/-- `firstOf p`. -/
def callFirst (p : @& Lists) : List Nat := firstOf p

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callFirst
#assert_axioms callFirst.certified.refines
#assert_axioms callFirst.certified.total

/-- `refines` of `callFirst` is `ModuleEntryCountedRefinesAt` at the program and the runtime of the
inline-closure header and headroom 0. -/
example :=
  (callFirst.certified.refines :
    EndToEnd.ModuleEntryCountedRefinesAt
      (EndToEnd.Closing.Input.headerProgram callFirst.certified.input
        callFirst.certified.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime callFirst.certified.input
        callFirst.certified.inline_closure)
      _ _ callFirst.certified.function callFirst.certified.declaration callFirst.certified.code 0)

/-- info: true -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains
    `CertiLean.Tactic.ModuleCountedHeaderTests.callFirst.certified.total

end CertiLean.Tactic.ModuleCountedHeaderTests
