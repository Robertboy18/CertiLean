/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Functions with `@[implemented_by]`

`lake exe certify --strict` exits with 1 on this module. Lean's compiler compiles the
implementation of a function with `@[implemented_by]` instead of the function, which has no
impure LCNF declaration in the module and is not certified. The report's trusted base has the
calls of the implementation:

* `added` is implemented by `UInt32.add`, an external function: `lean_uint32_add` is among the
  trusted external C functions.
* `multiple` is implemented by `Nat.lcm`, a function of another module: it is among the calls
  into other modules.
-/

/-- The first argument, compiled as `UInt32.add`. -/
@[implemented_by UInt32.add]
def added (a _ : UInt32) : UInt32 := a

/-- The first argument, compiled as `Nat.lcm`. -/
@[implemented_by Nat.lcm]
def multiple (m _ : Nat) : Nat := m
