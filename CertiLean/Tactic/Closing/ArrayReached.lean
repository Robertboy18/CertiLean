/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.EndToEnd.Certify.ContractArray
public import CertiLean.EndToEnd.Closing.Counted.ContractReached

/-!
# The claims of the array route at reached memories

The claims of the array route conclude a `ClightCallRunAt` under a tie of the caller's memory:
`ArrayModuleCallRefinesAt` (and `ArrayCallRefinesAt`, `ArrayCallRefines`,
`ArrayModuleCallRefines`) under the tie of the array route `GatedRouteTie (StringsDefined program)
(ThunksDefined program)`, `CountedArrayModuleCallRefinesAt` (and its single and dispatcher forms)
under that tie with the counts `CountsReady 0` (`GatedCountedTie True`), and
`ArrayContractCallRefinesAt` (and `ArrayContractCallRefines`, `HeaderArrayContractCallRefines`)
under the MPZ tie at the ghost `MpzGhost.withWord entry entryHeap` with the tie `RouteTie`. A
memory reached from the initial memory by emitted closure placements and constructor objects
(`ClosureEntryReached`) holds no array, string, thunk or MPZ object in its source heap, so each
of these ties holds there (`ClosureEntryReached.gatedRouteTie`,
`ClosureEntryReached.gatedCountedTie`, `ClosureEntryReached.mpzTied`,
`ClosureEntryReached.routeTieAt`), and the counts hold by `ClosureEntryReached.ready`. Each claim
`H` has the corollary `H.reachedRuns`: `CountedReachedRuns` at the runtime map of the claim, the
run from every reached memory with no premise on the arguments (`CountedReachedRuns.of_good`).
For every program, runtime, projection identifiers, module, function and body.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (GatedCountedTie GatedRouteTie RouteTie StringsDefined
  ThunksDefined)

variable {program : CheckedProgram} {runtime base : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}

/-- **The tie of the array route holds at a reached memory.** At every world, source state and
memory reached from the initial memory (`ClosureEntryReached`), the tie of the array route
`GatedRouteTie strings thunks` holds under every `strings` and `thunks`
(`ClosureEntryReached.routeTieAt` at the count of each header). -/
theorem ClosureEntryReached.gatedRouteTie {codeMap : Name → Value} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program codeMap allocation state memory)
    (strings thunks : Prop) : GatedRouteTie strings thunks allocation state memory :=
  let tie := reached.routeTieAt (·.header.references) strings
  ⟨tie.1, fun defined => ⟨(tie.2 defined).1, fun _ => (tie.2 defined).2⟩⟩

/-- **The tie of the array route with the counts holds at a reached memory.**
`GatedCountedTie counts strings thunks` holds at every reached memory under every `counts`,
`strings` and `thunks`: the tie by `ClosureEntryReached.gatedRouteTie`, the counts `CountsReady 0`
by `ClosureEntryReached.ready`. -/
theorem ClosureEntryReached.gatedCountedTie {codeMap : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached : ClosureEntryReached program codeMap allocation state memory)
    (counts strings thunks : Prop) :
    GatedCountedTie counts strings thunks allocation state memory :=
  ⟨reached.gatedRouteTie strings thunks, fun _ => (reached.ready dispatcherIds).2.1⟩

/-- **The array claim at reached memories.** `ArrayModuleCallRefinesAt` gives `CountedReachedRuns`
at the constant runtime map of `runtime`, in the model
`Source.Model.prims.withArrayCalls.closeCalls P`, from the arguments of the parameters that are
not void, with no premise on them: the tie of the array route holds at every reached memory
(`ClosureEntryReached.gatedRouteTie`). -/
theorem ArrayModuleCallRefinesAt.reachedRuns
    (refines : ArrayModuleCallRefinesAt program runtime projectionIds P function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.withArrayCalls.closeCalls P) (nonvoidEntries declaration.params.toList)
      function declaration code :=
  CountedReachedRuns.of_good
    (good := fun _ _ => GatedRouteTie (StringsDefined program) (ThunksDefined program))
    (fun reached => reached.gatedRouteTie _ _)
    fun _ _ arguments state entryState result bodyState typed _ =>
      refines arguments state entryState result bodyState typed

/-- `ArrayModuleCallRefinesAt.reachedRuns` at the module `[declaration]`. -/
theorem ArrayCallRefinesAt.reachedRuns
    (refines : ArrayCallRefinesAt program runtime projectionIds function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.withArrayCalls.closeCalls [declaration])
      (nonvoidEntries declaration.params.toList) function declaration code :=
  ArrayModuleCallRefinesAt.reachedRuns refines

/-- `ArrayCallRefinesAt.reachedRuns` at `arrayRuntime program ghost` for every ghost. -/
theorem ArrayCallRefines.reachedRuns
    (refines : ArrayCallRefines program function declaration code) :
    ∀ ghost, CountedReachedRuns program (fun _ _ => arrayRuntime program ghost) dispatcherIds
      (Source.Model.prims.withArrayCalls.closeCalls [declaration])
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun ghost => (refines ghost).reachedRuns

/-- `ArrayModuleCallRefinesAt.reachedRuns` at `arrayRuntime program ghost` for every ghost. -/
theorem ArrayModuleCallRefines.reachedRuns
    (refines : ArrayModuleCallRefines program P function declaration code) :
    ∀ ghost, CountedReachedRuns program (fun _ _ => arrayRuntime program ghost) dispatcherIds
      (Source.Model.prims.withArrayCalls.closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun ghost => (refines ghost).reachedRuns

/-- **The counted array claim at reached memories.** `CountedArrayModuleCallRefinesAt` gives
`CountedReachedRuns` at the constant runtime map of `runtime`, in the model
`Source.Model.prims.withArrayCalls.closeCalls P`, from the arguments of the parameters that are
not void, with no premise on them: the tie of the array route and the counts hold at every
reached memory (`ClosureEntryReached.gatedCountedTie`). -/
theorem CountedArrayModuleCallRefinesAt.reachedRuns
    (refines :
      CountedArrayModuleCallRefinesAt program runtime projectionIds P function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.withArrayCalls.closeCalls P) (nonvoidEntries declaration.params.toList)
      function declaration code :=
  CountedReachedRuns.of_good
    (good := fun _ _ => GatedCountedTie True (StringsDefined program) (ThunksDefined program))
    (fun reached => reached.gatedCountedTie _ _ _)
    fun _ _ arguments state entryState result bodyState typed _ =>
      refines arguments state entryState result bodyState typed

/-- `CountedArrayModuleCallRefinesAt.reachedRuns` at the module `[declaration]`. -/
theorem CountedArrayCallRefinesAt.reachedRuns
    (refines : CountedArrayCallRefinesAt program runtime projectionIds function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (Source.Model.prims.withArrayCalls.closeCalls [declaration])
      (nonvoidEntries declaration.params.toList) function declaration code :=
  CountedArrayModuleCallRefinesAt.reachedRuns refines

/-- `CountedArrayCallRefinesAt.reachedRuns` at `arrayRuntime program ghost` for every ghost. -/
theorem CountedArrayCallRefines.reachedRuns
    (refines : CountedArrayCallRefines program function declaration code) :
    ∀ ghost, CountedReachedRuns program (fun _ _ => arrayRuntime program ghost) dispatcherIds
      (Source.Model.prims.withArrayCalls.closeCalls [declaration])
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun ghost => (refines ghost).reachedRuns

/-- `CountedArrayModuleCallRefinesAt.reachedRuns` at `arrayRuntime program ghost` for every
ghost. -/
theorem CountedArrayModuleCallRefines.reachedRuns
    (refines : CountedArrayModuleCallRefines program P function declaration code) :
    ∀ ghost, CountedReachedRuns program (fun _ _ => arrayRuntime program ghost) dispatcherIds
      (Source.Model.prims.withArrayCalls.closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun ghost => (refines ghost).reachedRuns

/-- **The contract claim at the reads of the array table at reached memories.**
`ArrayContractCallRefinesAt` over `base` gives `CountedReachedRuns` at the runtime map
`contractArrayRuntimeOver base` of the ghost `MpzGhost.withWord entry entryHeap`, in the model
`Source.Model.prims.withArrayCalls.closeCalls [declaration]`, from the source arguments
themselves, with no premise on them: the MPZ tie (`ClosureEntryReached.mpzTied`) and the tie of
the array route (`ClosureEntryReached.routeTieAt`) hold at every reached memory. -/
theorem ArrayContractCallRefinesAt.reachedRuns
    (refines : ArrayContractCallRefinesAt program base projectionIds function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap => contractArrayRuntimeOver base (MpzGhost.withWord entry entryHeap))
      projectionIds (Source.Model.prims.withArrayCalls.closeCalls [declaration]) id function
      declaration code :=
  CountedReachedRuns.of_good
    (good := fun entry entryHeap allocation state memory =>
      MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
        RouteTie (StringsDefined program) allocation state memory)
    (fun reached => ⟨reached.mpzTied _, reached.routeTieAt _ _⟩)
    fun entry entryHeap arguments state entryState result bodyState typed _ =>
      refines entry entryHeap arguments state entryState result bodyState typed

/-- `ArrayContractCallRefinesAt.reachedRuns` over `dispatcher program` at `dispatcherIds`. -/
theorem ArrayContractCallRefines.reachedRuns
    (refines : ArrayContractCallRefines program function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (dispatcher program) (MpzGhost.withWord entry entryHeap))
      dispatcherIds (Source.Model.prims.withArrayCalls.closeCalls [declaration]) id function
      declaration code :=
  ArrayContractCallRefinesAt.reachedRuns refines

/-- `ArrayContractCallRefinesAt.reachedRuns` over the data runtime of the inline-closure header at
the generated-main projection identifiers. -/
theorem HeaderArrayContractCallRefines.reachedRuns
    (refines : HeaderArrayContractCallRefines program function declaration code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver
          (DataRuntime dispatcherBase program
            Program.GeneratedMainInlineHeader.identifiers.projection)
          (MpzGhost.withWord entry entryHeap))
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withArrayCalls.closeCalls [declaration]) id function declaration code :=
  ArrayContractCallRefinesAt.reachedRuns refines

end CertiLean.EndToEnd
