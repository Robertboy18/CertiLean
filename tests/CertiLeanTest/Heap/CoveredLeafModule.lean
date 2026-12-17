/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeafModule
import CertiLeanTest.Heap.CoveredLeafRun

/-!
# The premises of the closed calls of a covered module with big-number leaves

`CoveredModule.leafCallRunsAbove` asks of the premise `above` of caller worlds that it pass to
later worlds and to larger sets of reserved blocks, and of the premise `extra` a tie to a headed
ghost, the keeping laws and that it read the source state only through its heap. Proved here: the
tie `MpzTied ghost.headed entry` of every framed ghost and every entry world reads the source state
only through its heap (`mpzTied_heaps`), so with `mpzTied_premises` and the premise of caller
worlds that always holds, the closed calls of every covered module are
`CoveredCallRunsKindAbove Payload.Leaf (MpzTied ghost.headed entry)`. The covered modules of the
tests (`fieldOfOwned_coveredModule`, `Heap/OwnedCallCovered.lean`) are instances of the module.
-/

namespace CertiLeanTest.CoveredLeafModule

open Lean
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The tie `MpzTied ghost entry` reads the source state only through its heap. -/
theorem mpzTied_heaps (ghost : MpzGhost) (entry : BlockAllocation) :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
      ⦃memory : Memory.State⦄,
      MpzTied ghost entry allocation source memory → later.heap = source.heap →
        MpzTied ghost entry allocation later memory :=
  fun _ _ _ _ tied heap_eq => ⟨tied.1, by rw [heap_eq]; exact tied.2⟩

/-- **The closed calls of every covered module are counted runs from big-number leaves, at the
tie of every framed ghost.** For every covered module `P`, every framed ghost and every entry
world, the closed calls of `P` are `CoveredCallRunsKindAbove Payload.Leaf
(MpzTied ghost.headed entry)` from every caller world (`CoveredModule.leafCallRunsAbove`, with
`mpzTied_premises` and `mpzTied_heaps`). -/
theorem leafCallRunsAbove_mpzTied {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation) :
    CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf (MpzTied ghost.headed entry)
      (fun _ _ _ => True) program runtime projectionIds
      { primitives with
        call :=
          CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave }
      signatures :=
  let premises := CertiLeanTest.CoveredLeafRun.mpzTied_premises framed projectionIds entry
  module.leafCallRunsAbove (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    premises.1 premises.2.1 premises.2.2.1 premises.2.2.2.1 premises.2.2.2.2.1
    premises.2.2.2.2.2.1 premises.2.2.2.2.2.2.1 premises.2.2.2.2.2.2.2.1
    premises.2.2.2.2.2.2.2.2 (mpzTied_heaps ghost.headed entry)

end CertiLeanTest.CoveredLeafModule
