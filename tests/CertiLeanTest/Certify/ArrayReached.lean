/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ArrayReached
import CertiLeanTest.Certify.ArrayCall
import CertiLeanTest.Certify.ArrayModule
import CertiLeanTest.Certify.ContractModule
import CertiLeanTest.Certify.StringCall

/-!
# Tests for the claims of the array route at reached memories

Each claim of the array route has the corollary `reachedRuns`: `EndToEnd.CountedReachedRuns`, the
run of the function from every memory reached from the initial memory of the program by emitted
closure placements and constructor objects, with no premise on the arguments, where the ties of
the array route, the MPZ tie and the counts are derived (`EndToEnd/Closing/ArrayReached.lean`).
The examples state it for the certified claims of six functions of the array tests: `single`
(`EndToEnd.ArrayCallRefines`), `getAt` (`EndToEnd.CountedArrayCallRefines`), `mkPair`
(`EndToEnd.ArrayModuleCallRefines`), `pairOf` (`EndToEnd.CountedArrayModuleCallRefines`),
`isLong` (`EndToEnd.ArrayContractCallRefines`) and `Cursor.left`
(`EndToEnd.HeaderArrayContractCallRefines`). These are examples; the corollaries hold for every
program, function and body.
-/

namespace CertiLeanTest.Certify.ArrayReached

open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLeanTest.Certify.ArrayCall CertiLeanTest.Certify.ArrayModule
open CertiLean.Tactic.ContractModuleTests CertiLeanTest.Certify.StringCall

/-- The array claim of `single` from every reached memory, at every ghost. -/
example (ghost : MpzGhost) :
    CountedReachedRuns single.certified.program (fun _ _ => arrayRuntime single.certified.program ghost)
      dispatcherIds (Source.Model.prims.withArrayCalls.closeCalls [single.certified.declaration])
      (nonvoidEntries single.certified.declaration.params.toList) single.certified.function
      single.certified.declaration single.certified.code :=
  single.certified.refines.reachedRuns ghost

/-- The counted array claim of `getAt` from every reached memory, at every ghost. -/
example (ghost : MpzGhost) :
    CountedReachedRuns getAt.certified.program (fun _ _ => arrayRuntime getAt.certified.program ghost)
      dispatcherIds (Source.Model.prims.withArrayCalls.closeCalls [getAt.certified.declaration])
      (nonvoidEntries getAt.certified.declaration.params.toList) getAt.certified.function
      getAt.certified.declaration getAt.certified.code :=
  getAt.certified.refines.reachedRuns ghost

/-- The module array claim of `mkPair` from every reached memory, at every ghost. -/
example : ∃ P, ∀ ghost : MpzGhost,
    CountedReachedRuns mkPair.certified.program (fun _ _ => arrayRuntime mkPair.certified.program ghost)
      dispatcherIds (Source.Model.prims.withArrayCalls.closeCalls P)
      (nonvoidEntries mkPair.certified.declaration.params.toList) mkPair.certified.function
      mkPair.certified.declaration mkPair.certified.code :=
  ⟨_, mkPair.certified.refines.reachedRuns⟩

/-- The counted module array claim of `pairOf` from every reached memory, at every ghost. -/
example : ∃ P, ∀ ghost : MpzGhost,
    CountedReachedRuns pairOf.certified.program (fun _ _ => arrayRuntime pairOf.certified.program ghost)
      dispatcherIds (Source.Model.prims.withArrayCalls.closeCalls P)
      (nonvoidEntries pairOf.certified.declaration.params.toList) pairOf.certified.function
      pairOf.certified.declaration pairOf.certified.code :=
  ⟨_, pairOf.certified.refines.reachedRuns⟩

/-- The contract claim of `isLong` at the reads of the array table from every reached memory, at
the runtime of the ghost of each entry. -/
example :
    CountedReachedRuns isLong.certified.program
      (fun entry entryHeap => contractArrayRuntimeOver (dispatcher isLong.certified.program)
        (MpzGhost.withWord entry entryHeap))
      dispatcherIds (Source.Model.prims.withArrayCalls.closeCalls [isLong.certified.declaration]) id
      isLong.certified.function isLong.certified.declaration isLong.certified.code :=
  isLong.certified.refines.reachedRuns

/-- The contract claim of `Cursor.left` at the inline-closure header from every reached memory, at
the runtime of the ghost of each entry. -/
example :
    CountedReachedRuns Cursor.left.certified.program
      (fun entry entryHeap => contractArrayRuntimeOver
        (DataRuntime dispatcherBase Cursor.left.certified.program
          Program.GeneratedMainInlineHeader.identifiers.projection)
        (MpzGhost.withWord entry entryHeap))
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withArrayCalls.closeCalls [Cursor.left.certified.declaration]) id
      Cursor.left.certified.function Cursor.left.certified.declaration Cursor.left.certified.code :=
  Cursor.left.certified.refines.reachedRuns

end CertiLeanTest.Certify.ArrayReached
