/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.WarmShapedTails
public import CertiLean.EndToEnd.Contract.HeaderWarmShaped

/-!
# The contract route of shaped bodies with self tail calls that read statics and once cells

`Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`
(`EndToEnd/Contract/HeaderWarmShaped.lean`) is the warm claim of a shaped body without self tail
calls at the inline-closure header. This file states the same claim for a body whose witness
passes `BodyModule.validateCountedShapedAtWith checkObjectCases true`, whose arms may make self
tail calls:

* `Closing.Input.CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked`: the claim
  `EndToEnd.HeaderContractWarmShapedCallRefines` at the tie of `MpzGhost.withWord entry entryHeap`,
  from `SelfTailCallee.warmShapedOnCallRefinesAt` (`Contract/WarmShapedTails.lean`).

It has the premises of the claim without self tail calls and no other, and holds for every
program, every pair of tables and every stored value of the types of the cells.
-/

@[expose] public section

open Lean
open Lean.Compiler.LCNF

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ParametersShaped CallsShaped ObjectShape ShapeImplies HeapInvariant
    checkModule checkModule_sound)

namespace Closing

namespace Input

variable {input : Input}

/--
**The warm contract claim of a shaped body with self tail calls that reads ground statics and once
cells, at the inline-closure header and the constructor claims (compiler IR → C refinement under the contract
scope).**

`CalleeEntryReady.headerContractWarmShapedCallRefines_linked` for a witness that passes
`BodyModule.validateCountedShapedAtWith checkObjectCases true` (its arms may make self tail calls),
at the same claim `HeaderContractWarmShapedCallRefines`: `SelfTailCallee.warmShapedOnCallRefinesAt`
over the source primitives that read the stored values of both tables, at the tie of the framed
ghost `MpzGhost.withWord entry entryHeap` (`MpzGhost.withWord_framed`, whose laws include
`KeepsJump`). The primitives do not call the declaration's name: its name has no stored value (the
names of the tables are not the declaration's, `staticTableCheck` and `onceCellsCheck`), so its call
is a call of the source primitives (`Primitives.withWarmCells_call_other`), whose names are not the
declaration's (`SelfTailCallee.notPrimitive`).
-/
theorem CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (staticResults : ∀ entry ∈ pointers, signature.result entry.1 = none)
    (cellResults : ∀ entry ∈ cells, signature.result entry.1 = none)
    (table : BodyModule input.program
      (input.contractTableFunctions links selection intIds pointers cells))
    (tableStatics : table.statics = pointers) (tableCells : table.cells = cells)
    {excluded : List Name} {checked : List (Decl .impure)} {witness : ShapedWitness}
    (validated : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyModule.validateCountedShapedAtWith checkObjectCases true
          (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    HeaderContractWarmShapedCallRefines
      (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry) input.program
      (signature.locals input.declaration.name) input.directContext pointers cells value
      input.function input.declaration input.code := by
  intro entry entryHeap
  have framed := MpzGhost.withWord_framed entry entryHeap
  let f : SelfTailCallee input.program (headerContractRuntime input.program entry entryHeap) :=
    ⟨ready.callee body input.program (headerContractRuntime input.program entry entryHeap),
      ready.parametersNodup, ready.notExtern⟩
  have staticsFacts := of_staticTableCheck staticChecked
  have cellsFacts := of_onceCellsCheck cellsChecked
  have certifiedReady :=
    (BodyModule.validateCountedShapedAtWith_sound (certified := input.programCertificate)
      checkObjectCases_sound_claims witness input.code (validated entry entryHeap)).withWarmCells
      (stored := tablesStored pointers cells value)
      (fun name info cName found required => by
        rcases exists_mem_of_tablesStored found with ⟨static, member, rfl⟩ | ⟨cell, member, rfl⟩
        · exact staticsFacts.2 static member info cName required
        · exact cellsFacts.2 cell member info cName required)
      (fun _ found => contractTableFunctions_stored found)
  rw [tableStatics, tableCells] at certifiedReady
  have unstored : tablesStored pointers cells value input.declaration.name = none := by
    cases found : tablesStored pointers cells value input.declaration.name with
    | none => rfl
    | some _ =>
      rcases exists_mem_of_tablesStored (by rw [found]; rfl) with
        ⟨static, member, same⟩ | ⟨cell, member, same⟩
      · exact absurd same (staticsFacts.1 static member)
      · exact absurd same (cellsFacts.1 cell member)
  intro arguments state entryState bodyState result typed shaped below bound execution
  refine ClightCallRunAtWarm.allArguments (bindParams_length_eq_of_some bound)
    f.callee.parameters_length ?_
  exact f.warmShapedOnCallRefinesAt (certified := input.programCertificate)
    (primitives := Source.Model.prims.withWarmCells (tablesStored pointers cells value))
    (statics := StaticValues.mk pointers value) (value := value) rfl rfl (signature := signature)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CallsShaped.withWarmCells (CallsShaped.prim primResults) fun name found => by
      rcases exists_mem_of_tablesStored found with ⟨static, member, rfl⟩ | ⟨cell, member, rfl⟩
      · exact staticResults static member
      · exact cellResults cell member)
    (fun _ _ _ _ primitive => by
      have primitiveCall :
          (Source.Model.prims.withWarmCells (tablesStored pointers cells value)).call
            input.declaration.name _ _ _ _ := primitive
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other unstored] at primitiveCall
      exact f.notPrimitive (Source.Model.Prim.mem_primNames primitiveCall))
    (checkModule_sound moduleChecked) (framed.keeps _ entry) (framed.keepsIncrementZero entry)
    (framed.keepsReplaceStore entry) (framed.keepsPreserveTarget entry)
    (framed.keepsLetAssign entry) (framed.keepsJump entry)
    (fun R closed =>
      closedCallsRefineAt_contractTableFunctions
        (ready.countedPrimitivesRefineAt links linked
          (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
            Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
          sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
          (intIds := intIds) (entry := entry) framed) R closed)
    contractTableFunctions_declaration
    (fun slice claim shape => .of_constructorClaim slice claim shape)
    (staticReads_withWarmCells staticsFacts.1) valueTyped (onceReads_withWarmCells cellsFacts.1)
    certifiedReady arguments state entryState bodyState result typed shaped below bound execution

end Input

end Closing

end CertiLean.EndToEnd
