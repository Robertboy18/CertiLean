/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Join.ContractReads
public import CertiLean.EndToEnd.Rows.NatArithJoin
public import CertiLean.Simulation.Concrete.Heap.ScalarHeapKeeps

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The Nat arithmetic route of bodies with join points, object `cases`, calls and field reads

`Closing.Input.CalleeEntryReady.joinNatArithReadsDataRefines_linked` extends the Nat arithmetic
route of join bodies (`Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked`) by the
scalar and `usize` field reads of `ScalarPrefix.readCheck` (`sproj`, `uproj`), as
`Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked` extends the contract route: a
body that reads scalar fields of its structure parameters and adds, subtracts, multiplies,
divides or compares `Nat`s through the Nat arithmetic of `lean.h`. The entry premise is the
counts, the tie `MpzTied` and `ScalarHeapReady` (`HeaderNatArithScalarShapedCallRefines`):

* `ScalarHeapReady.natArithKeeps`: `ScalarHeapReady` has the laws `NatArithRun.NatArithKeeps` of
  a tie beside the counted Nat arithmetic: an MPZ object is no constructor, and the count write
  of the retained result of `Nat.mod` is a store at byte 0 of its block;
* `Closing.Input.CalleeEntryReady.joinNatArithReadsStepsRefines_linked`:
  `Closing.Input.CalleeEntryReady.joinCallsReadsRefinesOver` at `headerNatArithRuntime`, over the
  calls of the contracts (`CalleeEntryReady.countedPrimitivesRefineAt_of` at the tie and
  `ScalarHeapReady`) joined with those of the Nat arithmetic
  (`NatArithRun.callsRefineAt_selected_withCountsAnd` at `ScalarHeapReady.natArithKeeps`);
* `Closing.Input.CalleeEntryReady.joinNatArithReadsDataRefines_linked`: its form at the `let`
  check `joinStepCheck` of `BodyProfile.headerContractOver` or `ScalarPrefix.readCheck`, which the
  kernel evaluates.

Compiler IR → C refinement under the contract scope and the contracts of `Contract.NatArith.family`, for
every input, shape context, list of links, selections, call table and body that the premises
accept.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- **`ScalarHeapReady` has the laws of the counted Nat arithmetic** (`NatArithRun.NatArithKeeps`):
it survives a step that keeps every existing block (`ScalarHeapReady.keepsPreserveTarget`); the
allocation of an MPZ object, which is no constructor, beside such a step; and the retained result
of `Nat.mod`: the source increment of a heap object with the count write at byte 0 of its block
(`EmbeddedConstructorScalarHeapRelation.increment`) between a memory that keeps the existing blocks
and a later memory that agrees with it at every block valid before, in every world that extends
the world (every object keeps its block below the source frontier). -/
theorem ScalarHeapReady.natArithKeeps :
    CertiLean.Tactic.Header.NatArithRun.NatArithKeeps ScalarHeapReady where
  keeps := ScalarHeapReady.keepsPreserveTarget
  grows := fun n _ _ _ _ state _ _ ready relation preserved extension => by
    have kept := ScalarHeapReady.keepsPreserveTarget relation extension preserved ready
    intro address object objectFields usizeFields scalarBytes lookup payload
    by_cases fresh : address = state.next
    · subst fresh
      rw [CertiLean.Runtime.State.allocate_lookup] at lookup
      cases lookup
      simp [CertiLean.Runtime.HeapObject.initialMPZ] at payload
    · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address fresh] at lookup
      exact kept address object objectFields usizeFields scalarBytes lookup payload
  retained := fun _ address state _ _ allocation later _ _ _ _ step relation ready extension
      preserved effect agrees => by
    cases step with
    | heap lookup =>
    intro a o objectFields usizeFields scalarBytes found payload
    have before : ∃ earlier, state.heap a = some earlier := by
      by_cases here : a = address
      · subst here
        exact ⟨_, lookup⟩
      · dsimp only [CertiLean.Runtime.State.replaceObject] at found
        rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ here] at found
        exact ⟨_, found⟩
    obtain ⟨_, before⟩ := before
    have moved : later.embedding a = allocation.embedding a :=
      extension.toBlock_eq (relation.heapAddressBelow before)
    rw [moved]
    exact (EmbeddedConstructorScalarHeapRelation.increment
      (ScalarHeapReady.keepsPreserveTarget relation (BlockAllocation.Extends.refl _) preserved
        ready) lookup effect a o objectFields usizeFields scalarBytes found payload).ofAgreesAt
      (agrees _ (relation.heapBlockValid before))

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.Header

/-- **The Nat arithmetic claim of a join body with field reads.** At every entry world and entry
heap, the Clight function `function` refines the impure body `code` of `declaration`
(`ShapedCallRefinesAt`) over `headerNatArithRuntime`, under the counts at headroom `0`, the tie
`MpzTied` of the ghost `MpzGhost.withWord` of the entry world and heap, and `ScalarHeapReady` (the
target memory relates the scalar and `size_t` areas of the constructor objects of the source
heap): `HeaderNatArithShapedCallRefines` with `ScalarHeapReady` in its entry premise. -/
def HeaderNatArithScalarShapedCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          ScalarHeapReady allocation state memory) program
      (headerNatArithRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes function
      declaration code

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

/--
**The Nat arithmetic claim of a body with join points, object `cases`, calls and field reads
(compiler IR → C refinement under the contract scope and the contracts of `Contract.NatArith.family`).** As
`CalleeEntryReady.joinNatArithStepsRefines_linked`, for a body whose `let`s may also be scalar or
`usize` field reads of `ScalarPrefix.readCheck` (`letSound`): the Clight function of the input
refines its body with the calls of the declaration closed under the contracts and the Nat
arithmetic, from every caller memory that also has `ScalarHeapReady`
(`HeaderNatArithScalarShapedCallRefines`): `CalleeEntryReady.joinCallsReadsRefinesOver` over
`headerNatArithRuntime`, the object-tag layer `headerNatArithObjectTagLayer` and the closed
calls of `closedCallsRefineAt_contractCellFunctionsOr` over
`CalleeEntryReady.countedPrimitivesRefineAt_of` at the tie and `ScalarHeapReady` joined with
`NatArithRun.callsRefineAt_selected_withCountsAnd` at `ScalarHeapReady.natArithKeeps`
(`CallsRefineAt.or`). For every such input, shape context, list of links, selections, `let`
check and body.
-/
theorem CalleeEntryReady.joinNatArithReadsStepsRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {letCheck : LetDecl .impure → Bool} (body : input.JoinShapedCallsBody shapes letCheck)
    (letSound : ∀ declaration, letCheck declaration = true →
      JoinCallStep input.program
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.directContext input.function
          (input.contractCellFunctions links selection false intIds
            (NatArithRun.selectedFunctions natSelected) [])
          [input.declaration] declaration ∨
        JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
            declaration ∨
          ScalarPrefix.readCheck declaration = true) :
    HeaderNatArithScalarShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinCallsReadsRefinesOver inline (input.headerNatArithObjectTagLayer inline)
    (fun entry entryHeap =>
      have lifted : IsScalarRuntimeLayer.Includes
          (NatArithRun.extend
            (DataRuntime dispatcherBase input.program
              Program.GeneratedMainInlineHeader.identifiers.projection)
            (MpzGhost.withWord entry entryHeap)) :=
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar.lift _
      have contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries
          (headerNatArithRuntime input.program entry entryHeap)
          (MpzGhost.withWord entry entryHeap) :=
        (ContractLayer.includesOf_union _ _ _).lift _
      closedCallsRefineAt_contractCellFunctionsOr
        ((ready.countedPrimitivesRefineAt_of links linked (lifted.lift _)
          (ContractLayer.includes_extend _ _) sliced
          (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
          (intIds := intIds) (ghost := MpzGhost.withWord entry entryHeap)
          (good := fun allocation state memory =>
            MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
              ScalarHeapReady allocation state memory)
          (fun _ _ _ _ _ relation both preserved =>
            (MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap)
              relation both.1 (BlockAllocation.Extends.refl _) preserved).2)
          (fun _ _ _ _ _ _ both relation extension preserved =>
            ⟨((MpzGhost.withWord_framed entry entryHeap).keeps _ entry).preserve both.1 relation
                extension preserved,
              ScalarHeapReady.keepsPreserveTarget relation extension preserved both.2⟩)).or
          (NatArithRun.callsRefineAt_selected_withCountsAnd (entry := entry) (lifted.lift _)
            (ContractLayer.includes_extend _ _) contracts
            ScalarHeapReady.natArithKeeps.next natSliced
            fun d member kind _ =>
              ready.canonical_ne (f := (NatArithRun.kindOp kind).source)
                (by cases kind <;> decide +kernel) d member))
        _ fun _ _ _ _ _ call => call)
    body letSound

/-- The Nat arithmetic claim of a body with join points, object `cases`, calls and field reads at
the `let` check of the tactic: `CalleeEntryReady.joinNatArithReadsStepsRefines_linked` at the `let`
check that takes a `let` of `joinStepCheck` at the contract profile
`BodyProfile.headerContractOver` and a call table `table` over the function map
`input.contractCellFunctions links selection false intIds (NatArithRun.selectedFunctions
natSelected) []` (`joinStepCheck_sound`) or a field read of `ScalarPrefix.readCheck`. For every
such input, shape context, list of links, selections, call table and body. -/
theorem CalleeEntryReady.joinNatArithReadsDataRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (table : BodyModule input.program
      (input.contractCellFunctions links selection false intIds
        (NatArithRun.selectedFunctions natSelected) []))
    (body : input.JoinShapedCallsBody shapes fun declaration =>
      joinStepCheck
          (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls [input.declaration])
            (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
              Program.GeneratedMainInlineHeader.identifiers.projection))
          table [input.declaration] input.directContext input.function declaration ||
        ScalarPrefix.readCheck declaration) :
    HeaderNatArithScalarShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinNatArithReadsStepsRefines_linked inline links linked sliced natSliced body
    fun _ checked => ((Bool.or_eq_true _ _).mp checked).elim
      (fun step => (joinStepCheck_sound step).imp id Or.inl) fun read => .inr (.inr read)

end Input

end Closing

end CertiLean.EndToEnd
