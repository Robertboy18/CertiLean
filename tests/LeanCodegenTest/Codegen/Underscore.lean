/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Functions whose names start with an underscore

`lake exe certify --strict` exits with 1 on this module. The names of these definitions are
internal, and none has an impure LCNF declaration in the module; certify lists a
constant by its origin (it has declaration ranges, which Lean records for the declarations of the
source), not by the spelling of its name:

* `_added` and `_multiple` have `@[implemented_by]`: Lean's compiler compiles `UInt32.add` and
  `Nat.lcm` in their place. They are not certified, and the external function
  `lean_uint32_add (UInt32.add)` and the call into `Nat.lcm` are in the trusted base.
* `_chosen` is noncomputable: it is not certified.
-/

namespace LeanCodegenTest.Codegen.Underscore

/-- The first argument; Lean's compiler compiles `Nat.lcm` instead. -/
@[implemented_by Nat.lcm] def _multiple (m _ : Nat) : Nat := m

/-- The first argument; Lean's compiler compiles `UInt32.add` instead. -/
@[implemented_by UInt32.add] def _added (a _ : UInt32) : UInt32 := a

/-- A natural number that `Classical.choice` chooses; it has no code. -/
noncomputable def _chosen : Nat := Classical.choice ⟨0⟩

end LeanCodegenTest.Codegen.Underscore
