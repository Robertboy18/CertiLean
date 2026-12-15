/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on a final `lean_dec` of a constructor

`dropOption` takes an owned `Option (UInt32 × UInt32)` and returns a scalar. The `export`
attribute turns off borrow inference, so Lean 4.35 emits `lean_dec(o)` before the return:
`dec o 1 true false`, the decrement that tests for a scalar first, since `none` is the tagged
scalar `box(0)`. The counted route takes no nonpersistent decrement. The run-check route
(`Tactic.Certify.RunCheck`) certifies it: the header of the inline-closure configuration declares
`lean_dec` as an external function, the run check `BodyProfile.checkRun` takes the decrement
through the header certificate of the external decrement declarations (the `decCall` node of
`LocalsRunReady`, at either check flag), and `refines` is `ArgumentsCountedRefines` at the header
program, runtime and projection identifiers, with the premise `Runtime.ArgumentsReady` of the
arguments. The route states no total. A `lean_dec` of an object that is not a constructor (a
`Nat`, an MPZ object at least `2^63`) stays rejected (`RunCheck.candidate`).
-/

namespace CertiLeanTest.Heap.CheckedDecRun

/-- Drops an owned optional pair. -/
@[export certilean_test_drop_option]
def dropOption (_o : Option (UInt32 × UInt32)) (x : UInt32) : UInt32 := x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean dropOption

/-- The impure body of `dropOption` starts with `dec o 1 true false none`, the `lean_dec` of its
owned parameter. -/
example : ∃ objectId rest, dropOption.certified.code = .dec objectId 1 true false none rest :=
  ⟨_, _, rfl⟩

/-- `refines` of `dropOption` is `ArgumentsCountedRefines` at the program and the runtime of the
inline-closure header, from headroom 0 to 0. -/
example :=
  (dropOption.certified.refines :
    CertiLean.CompCert.V318.Concrete.Runtime.ArgumentsCountedRefines
      (CertiLean.EndToEnd.Closing.Input.headerProgram dropOption.certified.input
        dropOption.certified.inline_closure)
      (CertiLean.EndToEnd.Closing.Input.headerRuntime dropOption.certified.input
        dropOption.certified.inline_closure)
      _ _ dropOption.certified.function dropOption.certified.declaration dropOption.certified.code 0 0)

/-- info: false -/
#guard_msgs in
#eval show Lean.CoreM Bool from
  return (← Lean.getEnv).contains `CertiLeanTest.Heap.CheckedDecRun.dropOption.certified.total

end CertiLeanTest.Heap.CheckedDecRun
