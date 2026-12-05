/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Functions certify must list, and a homonym of a constant it uses

Tests of the trust boundary of `lake exe certify`. This module imports nothing, and `--strict`
exits with 1 on it:

* `secret`, a private function, `_hidden`, a function whose name starts with an underscore,
  and `hygienic`, a function that a macro defines under a hygienic name, have C code in the
  module, and their names are internal (`Name.isInternal`). Certify lists a private
  definition, and every definition with an impure LCNF declaration in the module whatever its
  name (the implementation of the macro `boundary_hygienic` too, and the initialization
  function of `boundaryCounter`); the three are certified.
* `budget32` returns `kernelBudget.toUInt32`, where this module defines `kernelBudget` as
  `0` but implements it by `kernelValue`, `35000`, so its C code returns `35000`.
  `kernelBudget` is named like `LeanCodegen.Tactic.Codegen.kernelBudget`, `35000`, of the
  environment where certify proves the certificates; a copy of the definition of `budget32`
  there would name the constant of that environment, so `budget32.codegen.total` would be
  about a `budget32` that returns `35000`, not about this `budget32`, which returns `0`. A
  function that depends on a constant of the module that the certifying environment also
  has, other than one both import from the same module or an identical copy, is not
  certified; `budget` (a `Nat`) likewise.
* `hidden`, a private function that calls `UInt32.add`, is listed, not certified, and its
  external call `lean_uint32_add` is in the trusted base; the initialization function of an
  `initialize` without a name is listed; and `chosen`, a private noncomputable definition, which
  has no impure LCNF declaration, is listed, not certified.
-/

/-- The identity on `UInt32`, private. -/
private def secret (x : UInt32) : UInt32 := x

/-- The identity on `UInt32`, whose name starts with an underscore. -/
def _hidden (x : UInt32) : UInt32 := x

/-- A command that defines the identity on `UInt32` under a hygienic name `hygienic`. -/
macro "boundary_hygienic" : command => `(def hygienic (x : UInt32) : UInt32 := x)

boundary_hygienic

/-- The number `35000`. -/
@[inline] def kernelValue : Nat := 35000

namespace LeanCodegen.Tactic.Codegen

/-- The number `0`, implemented by `kernelValue`, `35000`. -/
@[implemented_by kernelValue, inline] def kernelBudget : Nat := 0

end LeanCodegen.Tactic.Codegen

/-- The number `LeanCodegen.Tactic.Codegen.kernelBudget`, `0`; its C code returns `35000`. -/
def budget (_ : UInt32) : Nat := LeanCodegen.Tactic.Codegen.kernelBudget

/-- `LeanCodegen.Tactic.Codegen.kernelBudget` as a `UInt32`, `0`; its C code returns `35000`. -/
def budget32 (_ : UInt32) : UInt32 := LeanCodegen.Tactic.Codegen.kernelBudget.toUInt32

/-- A counter that the module's initialization creates; its initialization function has a
private hygienic name. -/
initialize boundaryCounter : IO.Ref Nat ← IO.mkRef 0

/-- The successor on `UInt32`, private; its C code calls `lean_uint32_add`. -/
private def hidden (x : UInt32) : UInt32 := x + 1

initialize
  IO.println "initialized"

/-- A `UInt32` that `Classical.choice` picks, private and noncomputable. -/
private noncomputable def chosen : UInt32 := Classical.choice ⟨0⟩
