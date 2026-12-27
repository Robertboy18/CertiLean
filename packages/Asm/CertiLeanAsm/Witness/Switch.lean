/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry

/-!
# Switch tables in the kernel

Tests of `CertiLean.Entry.compileSwitch_kernel`, the equation that lets the kernel evaluate the
switch oracle `Prototype.compileSwitch` of `Prototype.selectionOracle` (through `switch.kernel`):
at the dense table of 6 cases, which compiles to a decision tree, and at the dense tables of 8, 22
and 40 cases, which take the jump-table branch that reads the targets from a hash map. Each example
is one table, checked by `decide +kernel`.
-/

namespace CertiLean.Switch

open CompCert4Lean.Common.Switch CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- The targets of a jump table, `[]` at another tree. -/
def targets : comptree → List Nat
  | .CTjumptable _ _ a _ => a
  | _ => []

/-- Whether a tree is a jump table. -/
def isTable : comptree → Bool
  | .CTjumptable .. => true
  | _ => false

/-- The dense table of `n` cases: the key `i` goes to the target `i + 1`, for `i < n`. -/
def dense (n : Nat) : table := (List.range n).map fun (i : Nat) => (zOfInt (i : Int), i + 1)

/-- The modulus of a 32-bit switch, `2 ^ 32`. -/
def modulus : Z := zOfInt 4294967296

example : isTable (CompCert4Lean.Prototype.compileSwitch modulus 0 (dense 6)) = false := by
  rw [CertiLean.Entry.compileSwitch_kernel]; decide +kernel

example : targets (CompCert4Lean.Prototype.compileSwitch modulus 0 (dense 8)) =
    (List.range 8).map (· + 1) := by
  rw [CertiLean.Entry.compileSwitch_kernel]; decide +kernel

example : targets (CompCert4Lean.Prototype.compileSwitch modulus 0 (dense 22)) =
    (List.range 22).map (· + 1) := by
  rw [CertiLean.Entry.compileSwitch_kernel]; decide +kernel

example : targets (CompCert4Lean.Prototype.compileSwitch modulus 0 (dense 40)) =
    (List.range 40).map (· + 1) := by
  rw [CertiLean.Entry.compileSwitch_kernel]; decide +kernel

end CertiLean.Switch
