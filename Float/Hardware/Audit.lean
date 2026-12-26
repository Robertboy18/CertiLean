/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanHardware
import CertiLean.Tactic.Axioms

/-! Check that the public entry points exist and audit the entire imported bridge. -/

open CertiLean.IEEE

#assert_axioms SSE.add
  SSE.fma
  SSE.sqrt
  SSE.convert_number
  sse_widen
  sse_narrow
  Binary32.sse_neg
  Binary64.sse_neg
  Binary32.sse_test
  Binary64.sse_test
  Binary32.sse_to_int
  Binary64.sse_of_int
  Binary32.sse_of_word
  Binary64.sse_to_word
  Binary32.total_sse_add
  Binary64.total_sse_div

#assert_axioms prefix CertiLean.IEEE
