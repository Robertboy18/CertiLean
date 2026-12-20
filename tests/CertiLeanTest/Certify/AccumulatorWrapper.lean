/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.WrapperTyped
import Std.Data.DTreeMap.Internal.Queries

/-!
# The accumulator wrapper route

`Std.DTreeMap.Internal.Impl.Const.getEntryGED` starts the loop `getEntryGE?.go` with the
accumulator `none`, a scalar, and branches on its result. The loop applies the comparison closure
and calls itself in tail position with a new or the same accumulator. Certify proves the wrapper on
the accumulator route (`CaseWrapperRefines.accumulator`, `proveAccumulator`). This file pins the
premises of its claim beside the forwarded arguments:
* `ApplicationsKeepCounts`: the closure applications of the loop raise no count;
* `SelfTailCallsFrom (HeapCountsFit 7)`: the self tail calls of the loop from heaps whose counts
  have room 7, the largest sum of the increments on a path of one iteration of the loop
  (`pathIncrements`).
-/

namespace CertiLean.Tactic.AccumulatorWrapperTests

open CertiLean.Tactic.WrapperTypedTests (claimText)

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean Std.DTreeMap.Internal.Impl.Const.getEntryGED

/--
info: "#[ParametersSpines on forwarded arguments, ApplicationsKeepCounts, SelfTailCallsFrom (HeapCountsFit 7)] | runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend The forwarded arguments and retained caller values must be roots of a heap reached by closure and constructor placements."
-/
#guard_msgs in
#eval claimText ``Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines

end CertiLean.Tactic.AccumulatorWrapperTests
