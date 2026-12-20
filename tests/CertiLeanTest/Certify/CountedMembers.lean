/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# A caller that releases the results of calls of a member

`quadOf x := let y := twice x; twice y + y` compiles to

```
let y := twice x; let z := twice y; let w := Nat.add z y; dec y; dec z; return w
```

with `twice` a member of its module (not inlined). It releases two locals bound by calls of a
member, each a nonpersistent `dec` of an owned `Nat`. The body of `twice` returns the result of
`Nat.add`, the shape of `doubleDeclaration` in tests/CertiLeanTest/Heap/BigResults.lean, whose
calls return big numbers by `bigResult_closedCall` (Runtime/Contract/BigResults.lean).
`quadOf.certified.refines` is the `EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` of
its module `[quadOf, twice]`, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked`: the contract module
route with drops and the Nat arithmetic of `lean.h`, at the names of the members whose bodies
return big numbers (`bigResultNames`). It is one example: the route takes every module whose
bodies pass `ContractLine.checkCountedWith true [] []` and whose `let`s pass
`countedBigLetsModule` at those names.

`labelLen` stays rejected: it releases the result of the member `label`, a string, which is not a
big number, so its `let` fails `countedBigLetsModule` and the route does not take the module.
-/

namespace CertiLean.Tactic.CountedMembersTests

/-- Twice its argument. -/
@[noinline] def twice (x : Nat) : Nat := x + x

/-- `twice (twice x) + twice x`: it releases the results of both calls of `twice`. -/
def quadOf (x : Nat) : Nat :=
  let y := twice x
  twice y + y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean quadOf

/-- The claim of `quadOf` at its module, from arguments that are big numbers. -/
example : EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines quadOf.certified.program
    (List.map EndToEnd.Closing.Input.declaration
      [quadOf.certified.input,
        quadOf.certified.callee.CertiLean.Tactic.CountedMembersTests.twice.input])
    quadOf.certified.function quadOf.certified.declaration quadOf.certified.code :=
  quadOf.certified.refines

/-- The decimal digits of its argument. -/
@[noinline] def label (x : Nat) : String := toString x

/-- The length of `label x` plus `x`: it releases the result of `label`, a string. -/
def labelLen (x : Nat) : Nat := (label x).length + x

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.CountedMembersTests.labelLen (witness rc (hole), without node checks): let _x.4 := CertiLean.Tactic.CountedMembersTests.label x.3; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: array: a `let` of a body of the module that the body drops calls an operation of the `Array` table whose result can be a heap address (`immediateBigLets`)
-/
#guard_msgs (drop warning, all) in
certilean labelLen

end CertiLean.Tactic.CountedMembersTests
