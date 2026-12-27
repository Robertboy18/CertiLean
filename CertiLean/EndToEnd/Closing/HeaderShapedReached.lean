/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.ContractTyped
public import CertiLean.EndToEnd.Closing.Counted.ContractReached
public import CertiLean.EndToEnd.Closing.Join.Wrapper

/-!
# The shaped header contract claims at reached memories

The shaped claims of the contract route at the inline-closure header
(`HeaderContractShapedCallRefines`, `HeaderContractShapedModuleCallRefines`,
`HeaderContractTypedCallRefines`) and of its Nat arithmetic form
(`HeaderNatArithShapedCallRefines`, `HeaderNatArithShapedModuleCallRefines`) conclude, for every
entry world and entry heap, a `ClightCallRunAt` under `WithCounts 0` of the MPZ tie at the ghost
`MpzGhost.withWord entry entryHeap`, at the runtime of that ghost, from every typed terminating
source run whose arguments meet a premise on the source heap at the entry (`ParametersShaped` or
`ParametersOfTypes`). At every memory reached from the initial memory by emitted closure
placements and constructor objects (`ClosureEntryReached`), with the entry world the caller's
world and the entry heap the caller's heap, both caller conditions hold: the counts by
`ClosureEntryReached.ready` and the tie by `ClosureEntryReached.mpzTied`. So each claim `H` has the
corollary `H.reachedRuns`: `CountedReachedRuns` at the runtime map of the claim, the run from every
reached memory, with the premise on the arguments kept and no premise on the memory
(`CountedReachedRuns.of_tied`). The runtime map is stated unfolded (`headerContractRuntime`,
`headerNatArithRuntime`), as the layer `ContractLayer.extend` of the ghost over the data runtime
of the generated-main projection identifiers.

All of this holds for every program, shape context, type table and context, module, function and
body.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.Header

variable {program : CheckedProgram} {shapes : ShapeContext} {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}

/-- The generated-main projection identifiers, the identifiers of every claim here. -/
local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- The proof of each claim here from its source claim `refines`: `CountedReachedRuns.of_tied` at
the MPZ tie of the ghost `MpzGhost.withWord entry entryHeap`, which holds at every reached memory
(`ClosureEntryReached.mpzTied`). -/
local macro "tiedRuns " refines:term : term =>
  `(CountedReachedRuns.of_tied
      (tie := fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry)
      (fun reached => reached.mpzTied _)
      fun entry entryHeap arguments state entryState result bodyState =>
        $refines entry entryHeap arguments state entryState bodyState result)

/-- **The shaped header contract claim at reached memories**, at the premise
`ParametersShaped shapes`, in the model of the closed calls of `[declaration]`, from the source
arguments themselves, at the runtime map of the ghost of the caller's world and heap. -/
theorem HeaderContractShapedCallRefines.reachedRuns
    (refines : HeaderContractShapedCallRefines program shapes function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (DataRuntime dispatcherBase program headerIds)
          (MpzGhost.withWord entry entryHeap))
      headerIds (Source.Model.prims.closeCalls [declaration]) id function declaration code
      fun arguments state =>
        ParametersShaped shapes state.heap declaration.params.toList arguments :=
  tiedRuns refines

/-- **The shaped header contract module claim at reached memories**, at the premise
`ParametersShaped shapes`, in the model of the closed calls of `P`. -/
theorem HeaderContractShapedModuleCallRefines.reachedRuns
    (refines : HeaderContractShapedModuleCallRefines program shapes P function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (DataRuntime dispatcherBase program headerIds)
          (MpzGhost.withWord entry entryHeap))
      headerIds (Source.Model.prims.closeCalls P) id function declaration code
      fun arguments state =>
        ParametersShaped shapes state.heap declaration.params.toList arguments :=
  tiedRuns refines

/-- **The typed header contract claim at reached memories**, at the premise
`ParametersOfTypes table types`, in the model of the closed calls of `[declaration]`. -/
theorem HeaderContractTypedCallRefines.reachedRuns {table : TypeTable} {types : TableContext}
    (refines : HeaderContractTypedCallRefines program table types function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        ContractLayer.extend (DataRuntime dispatcherBase program headerIds)
          (MpzGhost.withWord entry entryHeap))
      headerIds (Source.Model.prims.closeCalls [declaration]) id function declaration code
      fun arguments state =>
        ParametersOfTypes table types state.heap declaration.params.toList arguments :=
  tiedRuns refines

/-- **The shaped header Nat arithmetic claim at reached memories**, at the premise
`ParametersShaped shapes`, in the model of the closed calls of `[declaration]`, at the runtime map
with the contracts of the Nat arithmetic (`NatArithRun.extend`) below the contract layer. -/
theorem HeaderNatArithShapedCallRefines.reachedRuns
    (refines : HeaderNatArithShapedCallRefines program shapes function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap => ContractLayer.extend
        (NatArithRun.extend (DataRuntime dispatcherBase program headerIds)
          (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap))
      headerIds (Source.Model.prims.closeCalls [declaration]) id function declaration code
      fun arguments state =>
        ParametersShaped shapes state.heap declaration.params.toList arguments :=
  tiedRuns refines

/-- **The shaped header Nat arithmetic module claim at reached memories**, at the premise
`ParametersShaped shapes`, in the model of the closed calls of `P`. -/
theorem HeaderNatArithShapedModuleCallRefines.reachedRuns
    (refines : HeaderNatArithShapedModuleCallRefines program shapes P function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap => ContractLayer.extend
        (NatArithRun.extend (DataRuntime dispatcherBase program headerIds)
          (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap))
      headerIds (Source.Model.prims.closeCalls P) id function declaration code
      fun arguments state =>
        ParametersShaped shapes state.heap declaration.params.toList arguments :=
  tiedRuns refines

end CertiLean.EndToEnd
