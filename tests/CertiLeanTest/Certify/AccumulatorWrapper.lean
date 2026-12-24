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
the accumulator route (`CaseWrapperRefines.accumulator`, `proveAccumulator`). The loop certificate
tracks ownership at every count, so the claim has no premise on the counts of the closure
applications or of the loop's self tail calls. The claim the report reads is
`refines_reached_assumed`, under the assumption `ArgumentsRepresent` at the table of `Impl` in place
of the premise that the forwarded values are spine values (`AccumulatorWrapperRootsRefines.assumed`),
and it gives `refines_reached` again (`AccumulatorWrapperRootsRefines.of_assumed`). So the claim
has no premise, and its one assumption is `ArgumentsRepresent` (`claimText`).
-/

namespace CertiLean.Tactic.AccumulatorWrapperTests

open CertiLean.Tactic.WrapperTypedTests (claimText)

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean Std.DTreeMap.Internal.Impl.Const.getEntryGED

/--
info: "#[] | runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend The forwarded arguments and retained caller values must be roots of a heap reached by closure and constructor placements. | assumptions #[CertiLean.Simulation.Concrete.Heap.ArgumentsRepresent]"
-/
#guard_msgs in
#eval claimText ``Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines

/--
info: "#[] | runtime CertiLean.CompCert.V318.Concrete.Runtime.ClosureApplicationRuntimeLayer.extend The forwarded arguments and retained caller values must be roots of a heap reached by closure and constructor placements. | assumptions #[]"
-/
#guard_msgs in
#eval claimText ``Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines_counted_paths

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines_counted_paths

/-- The operational proof recovers the original claim with the retained frame. -/
example : type_of% @Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines_reached_assumed := by
  intro call code
  intros
  apply CertiLean.EndToEnd.WrapperExecution.accumulator
  apply Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines_forwarded
    (call := call) (code := code) <;> assumption

/-- `getEntryGED.certified.refines_reached_assumed` gives `refines_reached` again. -/
example : type_of% @Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines_reached := by
  intro call code
  intros
  apply CertiLean.EndToEnd.AccumulatorWrapperRootsRefines.of_assumed
  apply Std.DTreeMap.Internal.Impl.Const.getEntryGED.certified.refines_reached_assumed
    (call := call) (code := code) <;> assumption

end CertiLean.Tactic.AccumulatorWrapperTests
