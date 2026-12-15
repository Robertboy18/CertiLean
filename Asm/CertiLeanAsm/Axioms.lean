/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms
import CertiLeanAsm.Every

/-!
# The axioms of the package's main theorems

The build of the package checks here that H1 (`Lockstep.clightAgrees`, `Lockstep.hypotheses`), the
headline forms (`headline`, `headlineCalls`, `behaves_of_returns`), the `computes` forms
(`computesAt`, `computes`, `computes_uint32`, `computes_uint64`, `computes_usize`, `computes_nat`)
and `computesEvery` use only `propext`, `Classical.choice` and `Quot.sound`: a new axiom anywhere
below them fails `lake build`. No module imports this one, so the check costs one elaboration.
-/

/-- info: #assert_axioms: checked 12, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms CertiLean.Lockstep.clightAgrees CertiLean.Lockstep.hypotheses CertiLean.headline
  CertiLean.headlineCalls CertiLean.behaves_of_returns CertiLean.computesAt CertiLean.computes
  CertiLean.computes_uint32 CertiLean.computes_uint64 CertiLean.computes_usize CertiLean.computes_nat
  CertiLean.computesEvery
