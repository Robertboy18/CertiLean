/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ObjTag
import CertiLean.Runtime.Contract.ClosureCompare

/-!
# The contract calls of the closure `cases` bodies hold on the contract route

`ClosureCasesReadyOn.closureCountedRecursiveOn` simulates a body certified by
`ClosureCasesReadyOn … contracts …` when the typed calls of the primitives refine over the map
`contracts` of the contract primitives to their C functions under `CountsReady 0` and
`ClosureHeapAnd code extra` (`contractsRefine`). On the contract route that premise holds at the
map `input.contractFunctionsTied links selection false intIds` and the extra premises
`MpzTied ghost entry :: extra`: it is `Input.CalleeEntryReady.closurePrimitivesRefineAt`, whose
invariant is `ClosureHeapAnd code (MpzTied ghost entry :: extra)` unfolded. The example below
states it for every input with a ready callee, every runtime with the `lean_is_scalar` layer, every
contract selection that slices the program and every ghost with the frame law.
-/

namespace CertiLeanTest.ContractCases

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.Closing

example {input : Input} (ready : input.CalleeEntryReady)
    (links : List (Lean.Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {code : Lean.Name → Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    CallsRefineAt (WithCounts 0 (ClosureHeapAnd code (MpzTied ghost entry :: extra)))
      input.program (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
      (input.contractFunctionsTied links selection false intIds) CertiLean.Source.Model.prims.call :=
  ready.closurePrimitivesRefineAt links linked isScalar sliced framed preserves

end CertiLeanTest.ContractCases
