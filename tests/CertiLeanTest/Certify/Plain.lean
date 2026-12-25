/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A module that does not import the certifying machinery

The module imports only `Init`. `lake exe certify CertiLeanTest.Certify.Plain`
records and bridges each function in the module's own environment and checks
the certificates in a second environment that imports
`Tactic.Certify.Certify`. All four functions are certified with total correctness in every
runtime: `pick` (fragment `return`), `limit` (fragment `straightLine`), and
`twice`, which adds, and `quadruple`, which calls `twice` (fragment `calls`); the
report lists `lean_uint32_add`, which `quadruple` reaches through `twice`,
among the functions of `lean.h` defined by their table body, not among the
trusted external C functions.
-/

namespace CertiLean.Tactic.PlainTests

/-- The `UInt32` argument, ignoring a byte. -/
def pick (_ : UInt8) (y : UInt32) : UInt32 := y

/-- The constant `UInt16` value `300`, ignoring a `UInt16`. -/
def limit (_ : UInt16) : UInt16 := 300

/-- `x + x`, wrapping; not inlined, so `quadruple` calls it. -/
@[noinline] def twice (x : UInt32) : UInt32 := x + x

/-- `twice (twice x)`. -/
def quadruple (x : UInt32) : UInt32 := twice (twice x)

end CertiLean.Tactic.PlainTests
