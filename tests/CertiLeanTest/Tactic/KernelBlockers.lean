/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Base.KernelBlockers
import CertiLean.Impure.Check

/-!
# Tests for `#kernel_blockers` and `#assert_kernel_reducible`

The readiness checker `validateDecl` reaches no kernel blocker. A `partial`
definition is reported as opaque, a definition through `WellFounded.fix` as
well-founded, and `Classical.choice` as an axiom; `@[kernel_exempt]` makes
`#assert_kernel_reducible` accept a reported constant.
-/

set_option maxHeartbeats 400000

#assert_kernel_reducible CertiLean.validateDecl

namespace CertiLean.Tactic.KernelBlockersTests

/-- A `partial` definition: the kernel sees an opaque constant. -/
partial def spin (n : Nat) : Nat := spin (n + 1)

/-- A definition that reaches `spin`. -/
def afterSpin (n : Nat) : Nat := spin n + 1

/-- A definition by well-founded recursion on a lexicographic measure. -/
def ackermann : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)
termination_by m n => (m, n)

/-- A definition that chooses a value. -/
noncomputable def chosen : Nat := Classical.choice ⟨0⟩

/--
info: CertiLean.Tactic.KernelBlockersTests.spin [opaque], via [CertiLean.Tactic.KernelBlockersTests.afterSpin,
 CertiLean.Tactic.KernelBlockersTests.spin]
-/
#guard_msgs in
#kernel_blockers afterSpin 3

/--
info: CertiLean.Tactic.KernelBlockersTests.ackermann._unary [well-founded], via [CertiLean.Tactic.KernelBlockersTests.ackermann,
 CertiLean.Tactic.KernelBlockersTests.ackermann._unary]
-/
#guard_msgs in
#kernel_blockers ackermann 2 3

/-- info: Classical.choice [axiom], via [CertiLean.Tactic.KernelBlockersTests.chosen, Classical.choice] -/
#guard_msgs in
#kernel_blockers chosen

/-- info: no kernel blockers -/
#guard_msgs in
#kernel_blockers (List.range 5).map (· + 1)

-- The kernel has no case of its own for `Nat.log2`, so the scan goes into it.
/-- info: no kernel blockers -/
#guard_msgs in
#kernel_blockers Nat.log2 5

#guard !KernelBlockers.nativeConstants.contains ``Nat.log2

/--
error: #assert_kernel_reducible: kernel blockers
  CertiLean.Tactic.KernelBlockersTests.spin [opaque], via [CertiLean.Tactic.KernelBlockersTests.afterSpin,
   CertiLean.Tactic.KernelBlockersTests.spin]
-/
#guard_msgs in
#assert_kernel_reducible afterSpin

attribute [kernel_exempt "test: an opaque constant"] spin

#assert_kernel_reducible afterSpin

end CertiLean.Tactic.KernelBlockersTests
