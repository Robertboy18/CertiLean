/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeafRun
import CertiLean.Runtime.Contract.ClosureCompare

/-!
# The premises of the soundness of the covered runs with big-number leaves

`CoveredRunReady.leafRecursiveAbove` asks of its further entry premise `extra` a tie of the heap
to a headed ghost (`ties`), the laws of `TieKeeps` and the keeping laws `KeepsIncrementZero`,
`KeepsDecrement`, `KeepsRelease`, `KeepsErase`, `KeepsFree`, `KeepsReplaceStore` and
`KeepsPreserveTarget`, and of the calls `CoveredCallRunsKindAbove Payload.Leaf extra above`.
Proved here: for every framed ghost and every entry world, the tie `MpzTied ghost.headed entry`
meets every premise on `extra`; the ghost `MpzGhost.withWord` of every entry world and entry heap
is framed; and a module with no counted callee has `CoveredCallRunsKindAbove` at every kind,
invariant and premise.
-/

namespace CertiLeanTest.CoveredLeafRun

open Lean
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The tie `MpzTied ghost.headed entry` of a framed ghost meets every premise on `extra` of
`CoveredRunReady.leafRecursiveAbove`. -/
theorem mpzTied_premises {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation) :
    (∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        MpzTied ghost.headed entry allocation source memory →
          ghost.headed.Ties allocation source.heap memory) ∧
      TieKeeps projectionIds (MpzTied ghost.headed entry) ∧
      KeepsIncrementZero (MpzTied ghost.headed entry) ∧
      KeepsDecrement (MpzTied ghost.headed entry) ∧ KeepsRelease (MpzTied ghost.headed entry) ∧
      KeepsErase (MpzTied ghost.headed entry) ∧ KeepsFree (MpzTied ghost.headed entry) ∧
      KeepsReplaceStore (MpzTied ghost.headed entry) ∧
      KeepsPreserveTarget (MpzTied ghost.headed entry) :=
  ⟨fun tied => tied.2, framed.headed.keeps projectionIds entry,
    framed.headed.keepsIncrementZero entry, framed.headed.keepsDecrement entry,
    framed.headed.keepsRelease entry, MpzGhost.keepsErase _ entry, framed.headed.keepsFree entry,
    framed.headed.keepsReplaceStore entry, framed.headed.keepsPreserveTarget entry⟩

/-- At the ghost `MpzGhost.withWord entry entryHeap` of every entry world and entry heap, which is
framed, the tie meets every premise on `extra` of `CoveredRunReady.leafRecursiveAbove`. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    TieKeeps projectionIds (MpzTied (MpzGhost.withWord entry entryHeap).headed entry) ∧
      KeepsReplaceStore (MpzTied (MpzGhost.withWord entry entryHeap).headed entry) :=
  let premises := mpzTied_premises (MpzGhost.withWord_framed entry entryHeap) projectionIds entry
  ⟨premises.2.1, premises.2.2.2.2.2.2.2.1⟩

/-- With no counted callee, the calls are `CoveredCallRunsKindAbove` at the leaf kind, every
invariant and every premise of the caller worlds. -/
example {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop) :
    CoveredCallRunsKindAbove (certified := certified) CertiLean.Runtime.Payload.Leaf extra
      above program runtime projectionIds primitives fun _ => none :=
  CoveredCallRunsKindAbove.none

end CertiLeanTest.CoveredLeafRun
