/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloat
import CertiLean.Tactic.Axioms

/-! Check that the public entry points exist and audit the entire imported bridge. -/

open CertiLean.IEEE

#assert_axioms Binary32.total_add
  Binary64.total_div
  Binary32.to_word
  Binary64.of_word
  Binary32.rounded_mul
  Binary64.rounded_fma
  total_narrow
  total_widen
  Binary32.export_binary
  Binary64.export_binary
  Binary32.export_iff
  Binary64.export_iff
  export_call_iff
  Binary32.to_exit
  Binary64.total_iff
  Binary64.bits_at
  Binary64.read_eq
  Binary64.read_refines
  Size.signed
  Size.unsigned

#assert_axioms prefix CertiLean.IEEE
