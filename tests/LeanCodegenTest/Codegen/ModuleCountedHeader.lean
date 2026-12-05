/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the counted route of `certify_codegen` at the inline-closure header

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
projection identifiers and headroom 0 (`Closing.moduleEntryCountedRefinesAt_linked`): claim level
1 with the premise `CountsReady 0` at the entry, with the calls of the module closed and no
`total`.

`callFirst` returns `firstOf p`, the first field of a pair of lists.
-/

namespace LeanCodegen.Tactic.ModuleCountedHeaderTests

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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen callFirst

/-- `refines` of `callFirst` is `ModuleEntryCountedRefinesAt` at the program and the runtime of the
inline-closure header and headroom 0. -/
example :=
  (callFirst.codegen.refines :
    EndToEnd.ModuleEntryCountedRefinesAt
      (EndToEnd.Closing.Input.headerProgram callFirst.codegen.input
        callFirst.codegen.inline_closure)
      (EndToEnd.Closing.Input.headerRuntime callFirst.codegen.input
        callFirst.codegen.inline_closure)
      _ _ callFirst.codegen.function callFirst.codegen.declaration callFirst.codegen.code 0)

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains
    `LeanCodegen.Tactic.ModuleCountedHeaderTests.callFirst.codegen.total

end LeanCodegen.Tactic.ModuleCountedHeaderTests
