/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithCounted
public import CertiLean.EndToEnd.Closing.Join.Contract

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The Nat arithmetic route of bodies with join points, object `cases` and calls

`Closing.Input.CalleeEntryReady.joinNatArithStepsRefines_linked` runs the shaped join route with
call `let`s at the runtime `EndToEnd.headerNatArithRuntime`, the data runtime layers over
`EndToEnd.dispatcherBase` with the contracts of `Contract.NatArith.family` and of the slow paths,
under the counts at headroom `0` and the tie `MpzTied` of the ghost `MpzGhost.withWord` of every
entry world and entry heap (`EndToEnd.HeaderNatArithShapedCallRefines`). The call `let`s of the
body may name the contracts of the registry and the Nat arithmetic of `lean.h` of a list of kinds
(the function map `Closing.Input.contractCellFunctions` with the further map
`NatArithRun.selectedFunctions`), so a join body that adds, subtracts, multiplies, divides or
compares `Nat`s through them refines. It is `Closing.Input.CalleeEntryReady.joinCallsRefinesOver`
at the object-tag layer `Closing.Input.headerNatArithObjectTagLayer` and the primitive calls of
`CalleeEntryReady.countedPrimitivesRefineAt` joined with
`NatArithRun.callsRefineAt_selected_withCounts`. Compiler IR → C refinement under the contract scope and the
contracts of `Contract.NatArith.family`, for every input, shape context, list of links,
selections and body that the premises accept.
`Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked` is its form at the `let` check
`joinStepCheck` of the contract profile and a call table over that function map, which the kernel
evaluates (`joinStepCheck_sound`).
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
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.Header

/-- The claim of the shaped route at the runtime `headerNatArithRuntime`, under the counts at
headroom `0` and the tie `MpzTied (MpzGhost.withWord entry entryHeap) entry`, at every entry world
`entry` and entry heap `entryHeap`: every terminating run of `code` from typed arguments with the
parameter shapes of `shapes`, in a heap below its allocation frontier, in the model of the closed
calls of `declaration`, is a `ClightCallRunAt` of `function` in
`clightModel program (headerNatArithRuntime program entry entryHeap)`. -/
def HeaderNatArithShapedCallRefines (program : CheckedProgram) (shapes : ShapeContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ShapedCallRefinesAt (WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)) program
      (headerNatArithRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes function
      declaration code

namespace Closing

namespace Input

/-- The object-tag layer `ObjectTagLayer.header` at the program of an input evaluated with the
inline-closure header (`inline`), which is `input.headerProgram inline`
(`program_eq_headerProgram`), over the runtime `headerNatArithRuntime input.program entry
entryHeap`, whose `lean_is_scalar` layer is that of `DataRuntimeIncludes.dataRuntime`. -/
def headerNatArithObjectTagLayer (input : Input) (inline : input.inlineClosure = true)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    ObjectTagLayer input.program (headerNatArithRuntime input.program entry entryHeap) where
  includes := (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _).isScalar
  ids := Program.GeneratedMainInlineHeader.identifiers
  slice := input.program_eq_headerProgram inline ▸
    IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate input.programCertificate []
      (input.inlineHeader_build_eq inline)
  identifier := IsScalarRuntimeLayer.objectTag_identifier
  leanObjectType := IsScalarRuntimeLayer.leanObjectType_eq_objectType

variable {input : Input} {shapes : ShapeContext}

/--
**The Nat arithmetic claim of a body with join points, object `cases` and calls (compiler IR → C refinement
under the contract scope and the contracts of `Contract.NatArith.family`).** For an input
evaluated with the inline-closure header (`inline`) with the entry facts `CalleeEntryReady`, a
list `links` of names and Clight functions with `Header.ExternLink` of each (`linked`), a contract
selection that slices the program (`sliced`) and a list `natSelected` of kinds whose slices are in
the program (`natSliced`, `NatArithRun.Slice`), let the body have the facts
`JoinShapedCallsBody shapes` at a `let` check `letCheck` (`body`), every `let` of which is a call
`let` of the declaration's module over the function map
`input.contractCellFunctions links selection false intIds (NatArithRun.selectedFunctions
natSelected) []` at the top-half primitives with the partial applications of its arity
(`JoinCallStep`) or a projection or unbox `let` at the projection identifiers of the
generated-main inline header (`JoinDataStep`) (`letSound`). Then the Clight function of the input
refines its body with the calls of the declaration closed under the contracts and the Nat
arithmetic (`HeaderNatArithShapedCallRefines`): `CalleeEntryReady.joinCallsRefinesOver` over
`headerNatArithRuntime`, the object-tag layer `headerNatArithObjectTagLayer` and the closed calls
of `closedCallsRefineAt_contractCellFunctionsOr` over `CalleeEntryReady.countedPrimitivesRefineAt`
joined with `NatArithRun.callsRefineAt_selected_withCounts` (`CallsRefineAt.or`). For every such
input, shape context, list of links, selections, `let` check and body.
-/
theorem CalleeEntryReady.joinNatArithStepsRefines_linked (ready : input.CalleeEntryReady)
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
          declaration) :
    HeaderNatArithShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinCallsRefinesOver (input.headerNatArithObjectTagLayer inline)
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
        ((ready.countedPrimitivesRefineAt links linked lifted sliced
          (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
          (intIds := intIds) (entry := entry) (MpzGhost.withWord_framed entry entryHeap)).or
          (NatArithRun.callsRefineAt_selected_withCounts (lifted.lift _)
            (ContractLayer.includes_extend _ _) contracts natSliced fun d member kind _ =>
              ready.canonical_ne (f := (NatArithRun.kindOp kind).source)
                (by cases kind <;> decide +kernel) d member))
        _ fun _ _ _ _ _ call => call)
    body letSound

/-- The Nat arithmetic claim of a body with join points, object `cases` and calls at the `let`
check `joinStepCheck` of the contract profile `BodyProfile.headerContractOver` of the
inline-closure header at the data runtime layers over `EndToEnd.dispatcherBase` and a call table
`table` over the function map `input.contractCellFunctions links selection false intIds
(NatArithRun.selectedFunctions natSelected) []`:
`CalleeEntryReady.joinNatArithStepsRefines_linked`, whose `let`s are sound by
`joinStepCheck_sound`. For every such input, shape context, list of links, selections, call table
and body. -/
theorem CalleeEntryReady.joinNatArithDataRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (table : BodyModule input.program
      (input.contractCellFunctions links selection false intIds
        (NatArithRun.selectedFunctions natSelected) []))
    (body : input.JoinShapedCallsBody shapes
      (joinStepCheck
        (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls [input.declaration])
          (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
            Program.GeneratedMainInlineHeader.identifiers.projection))
        table [input.declaration] input.directContext input.function)) :
    HeaderNatArithShapedCallRefines input.program shapes input.function input.declaration
      input.code :=
  ready.joinNatArithStepsRefines_linked inline links linked sliced natSliced body
    fun _ checked => joinStepCheck_sound checked

end Input

end Closing

end CertiLean.EndToEnd
