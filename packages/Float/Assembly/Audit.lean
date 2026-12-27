/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloatAsm
import CertiLean.Tactic.Axioms

/-! Check that the public entry points exist and audit the entire imported bridge. -/

open CertiLean.IEEE

#assert_axioms Binary32.compCert
  Binary64.compCert
  compCert_widen
  compCert_narrow
  Binary32.computes_exit
  Binary64.computes_exit
  Binary32.total_exit
  Binary64.total_exit
  Standalone.initial
  Standalone.translated
  Standalone.exits
  Standalone.total
  Compiled.compile
  Compiled.exits
  Binary32.arithmetic_exits
  Binary64.arithmetic_exits
  Binary32.comparison_exits
  Binary64.comparison_exits
  Binary32.neg_exits
  Binary64.neg_exits
  widen_exits
  narrow_exits
  Binary32.matches_sse
  Binary64.matches_sse
  widen_matches_sse
  narrow_matches_sse
  single_to_int
  single_to_long
  float_to_int
  float_to_long
  int_to_single
  long_to_single
  int_to_float
  long_to_float

#assert_axioms prefix CertiLean.IEEE
