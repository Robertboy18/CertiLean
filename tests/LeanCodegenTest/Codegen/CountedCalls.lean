/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the counted route of `certify_codegen` on calls of functions of the module

Each function below calls a function of its own module (`bump` or `pairSelf`, not inlined), and
the body of one of the two has a nonpersistent increment `inc x` of a borrowed parameter that it
returns or stores. The module route (`Module.certify`) takes persistent counts only, and the
single-declaration counted route has no call target for the call, which it leaves as a hole
(phase G). The counted route on the module route (`Counted.certifyModule`) certifies each: it
adds the input and the line-route readiness of every other member of the module, a
`CalleeBodyReadyAt … true` theorem for the body of every
member, `f` included, by one kernel evaluation of `BodyModule.validateAt` at `counted = true` with
one call target per member (`BodyModule.validateAt_sound`), and `refines`, stated as
`EndToEnd.ModuleEntryCountedRefines` at headroom 0 (`Closing.moduleEntryCountedRefines` or, with
calls of functions of `lean.h` with a header row, `Closing.moduleEntryCountedRefines_linked`):
claim level 1 with the premise `CountsReady 0` at the entry, with the calls of the module closed;
stuck counts are accepted, the increments ask no room, and there is no `total`.

`pickByBump` returns one of two natural numbers after it compares `bump x` with `0`,
`keepIfTwice` calls `bump` twice before it compares, and `callPair` returns `pairSelf n`, whose
body increments `n` twice (the increments are in the callee, not in `callPair`). `callAdders`
returns `twoAdders n`, whose body partially applies a lifted lambda that is not a member of the
module and increments the closure; its claim is `EndToEnd.ModuleEntryCountedRefinesWith` with the
closures allocated at the arities of the members and of the lambda
(`Closing.moduleEntryCountedRefinesWith_linked`).
`lake exe certify --strict` exits with 0 on this module.
-/

namespace LeanCodegen.Tactic.CountedCallsTests

/-- `x + 1`, not inlined. -/
@[noinline]
def bump (x : UInt32) : UInt32 := x + 1

/-- `n` when `bump x` is `0`, else `m`. -/
def pickByBump (x : UInt32) (n m : Nat) : Nat := if bump x == 0 then n else m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pickByBump

/-- `refines` of the counted route on the module route is `ModuleEntryCountedRefines` at
headroom 0, over the declarations of `pickByBump` and its callee `bump`. -/
example :
    EndToEnd.ModuleEntryCountedRefines pickByBump.codegen.program
      ([pickByBump.codegen.input,
          pickByBump.codegen.callee.LeanCodegen.Tactic.CountedCallsTests.bump.input].map
        EndToEnd.Closing.Input.declaration)
      pickByBump.codegen.function pickByBump.codegen.declaration pickByBump.codegen.code 0 :=
  pickByBump.codegen.refines

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `LeanCodegen.Tactic.CountedCallsTests.pickByBump.codegen.total

/-- `n` when `bump (bump x)` is `7`, else `1`. -/
def keepIfTwice (x : UInt32) (n : Nat) : Nat := if bump (bump x) == 7 then n else 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen keepIfTwice

/-- The pair `(n, n)` of a borrowed natural number, not inlined. -/
@[noinline]
def pairSelf (n : @& Nat) : Nat × Nat := (n, n)

/-- `pairSelf n`. -/
def callPair (n : @& Nat) : Nat × Nat := pairSelf n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen callPair

/-- Two copies of the closure `fun x => x + n`, not inlined: the body partially applies the lifted
lambda, which is not a member of the module, and increments the closure once. -/
@[noinline]
def twoAdders (n : Nat) : (Nat → Nat) × (Nat → Nat) :=
  let h := fun x => x + n
  (h, h)

/-- `twoAdders n`. -/
def callAdders (n : Nat) : (Nat → Nat) × (Nat → Nat) := twoAdders n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen callAdders

/-- `refines` of `callAdders` is `ModuleEntryCountedRefinesWith` at headroom 0: the closures of the
partial applications are allocated at the arities of the declarations of the module and of the
partially applied lambda. -/
example :
    EndToEnd.ModuleEntryCountedRefinesWith callAdders.codegen.program
      (EndToEnd.dispatcher callAdders.codegen.program) EndToEnd.dispatcherIds
      (GlobalInfo.ofDecls
        (List.append
          ([callAdders.codegen.input,
              callAdders.codegen.callee.LeanCodegen.Tactic.CountedCallsTests.twoAdders.input].map
            EndToEnd.Closing.Input.declaration)
          (callAdders.codegen.evaluation.declarationsAt [1])))
      ([callAdders.codegen.input,
          callAdders.codegen.callee.LeanCodegen.Tactic.CountedCallsTests.twoAdders.input].map
        EndToEnd.Closing.Input.declaration)
      callAdders.codegen.function callAdders.codegen.declaration callAdders.codegen.code 0 :=
  callAdders.codegen.refines

end LeanCodegen.Tactic.CountedCallsTests
