/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Rows.Nat.AbsNatArithTables
import CertiLean.EndToEnd.Rows.NatIntArithDropsModule

/-! # Absolute values feeding calls of the Nat runtime table -/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/-- The arithmetic and absolute-value contracts under the Nat external table.
The outer layer adds the standard counted contracts at the same headed ghost. -/
def natAbsCallBase (program : CheckedProgram) (ghost : MpzGhost) : Concrete.Runtime.Interface :=
  NatExternal.extend (NatAbs.extend (IntArithRun.extend (dispatcher program) ghost) ghost) ghost

/-- Checked drops with absolute values, Nat arithmetic and Nat external calls. -/
def CountedDropsNatAbsCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedDropsModuleCallRefinesAtPrims Source.Model.prims.withNatCalls
    (natAbsCallBase program) MpzGhost.withMalloc program dispatcherIds P function declaration code

/-- Adding the absolute-value header preserves absence of every Nat external in
the checked function map. The empty static tables introduce no further targets. -/
private theorem absUnmapped {f : Name → Option Clight.Function}
    (fn : Clight.Function) (absent : ∀ op : Source.Model.NatCallOp, f op.name = none)
    (op : Source.Model.NatCallOp) :
    (f op.name).or (NatAbs.functions fn op.name) = none := by
  rw [absent op]
  cases op <;> rfl

/-- The arithmetic function map with the absolute-value header added last.
The Nat external table is checked separately against the resulting map. -/
def natAbsIntFunctions (input : Input) (members : List Input) (links : List (Name × Clight.Function))
    (selection : ContractSelection) (intSelected : Bool) (intIds : NatToIntClight.Identifiers)
    (natSelected : List NatArithClight.Kind) (arithSelected : List IntArithClight.Kind)
    (ids : NatAbsClight.Identifiers) (name : Name) : Option Clight.Function :=
  (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
    natSelected arithSelected [] [] name).or
      (NatAbs.functions (NatAbsClight.function Contract.NatComparison.objectPointer ids) name)

/-- Combine the arithmetic and absolute-value header proofs before adding
the external calls. Every call uses the same heap ghost, including a retained
big integer returned by absolute value. -/
theorem CalleeEntryReady.countedDropsNatAbsIntCallRefines
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (callees : ContractModuleCalleesReady input members (natAbsCallBase input.program)
      (input.natAbsIntFunctions members links selection intSelected intIds
        natSelected arithSelected ids) false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (natFunctions :
      ∀ op : Source.Model.NatCallOp,
        input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
          natSelected arithSelected [] [] op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : input.natAbsIntFunctions members links selection intSelected
      intIds natSelected arithSelected ids declaration.name = some function) :
    CountedDropsNatAbsCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  countedDropsModuleCallRefinesOverNats MpzGhost.withMalloc_framed
    (functions := input.natAbsIntFunctions members links selection intSelected
      intIds natSelected arithSelected ids)
    (fun entry entryHeap => by
      apply CallsRefineAt.on
      apply NatExternal.callsRefineAt_extend
      let ghost := (MpzGhost.withMalloc entry entryHeap).headed
      let base := NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost
      let runtime := ContractLayer.extend (NatArithRun.extend base ghost) ghost
      have lifted : DataRuntimeIncludes base input.program dispatcherIds :=
        ((dataRuntimeIncludes_dispatcher input.program).lift _).lift _
      have contracts : ContractLayer.IncludesOf Contract.NatAbs.family.entries runtime ghost :=
        ⟨fun call => by
          cases call with
          | entry member external_eq trace_eq rule =>
              exact Or.inl (Or.inl (Or.inr (.entry member external_eq trace_eq rule)))⟩
      have intContracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost :=
        ⟨fun call => by
          cases call with
          | entry member external_eq trace_eq rule =>
              exact Or.inl (Or.inl (Or.inl (Or.inr (.entry member external_eq trace_eq rule))))⟩
      exact ((ready.countedNatArithIntPrimitivesRefineAt links linked lifted.isScalar sliced
          intSliced natSliced notExtern (route := MpzGhost.mallocHeaded_route entry entryHeap)).or
        (IntArithRun.callsRefineAt_selected_withCountsRoute
          (route := MpzGhost.mallocHeaded_route entry entryHeap) ((lifted.isScalar.lift _).lift _)
          (ContractLayer.includes_extend _ _) intContracts arithSliced fun d found kind _ =>
            canonical_ne_of_members notExtern (f := (IntArithRun.intOp kind).name)
              (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
              d found)).or
        (targets.callsRefineAt_countedRoute (route := MpzGhost.mallocHeaded_route entry entryHeap)
          ((lifted.isScalar.lift _).lift _) ((lifted.refCount.lift _).lift _)
          (ContractLayer.includes_extend _ _) contracts intContracts
          (canonical_ne_of_members notExtern (f := ``Int.natAbs) (by decide +kernel))))
    callees lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    (absUnmapped _ natFunctions)
    (fun _ _ _ closed _ _ =>
      NatExternal.natCallsRefineAt NatExternal.CallInvariant.withCounts
        (NatExternal.includesOf_extend _ _) (NatExternal.defines_of_externals nodup externals)
        closed)
    member value mapped

/-- Combine the arithmetic and absolute-value header proofs before adding
the external calls. Every call uses the same heap ghost, including a retained
big integer returned by absolute value. -/
theorem CalleeEntryReady.countedDropsNatAbsCallRefines
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees : ContractModuleCalleesReady input members (natAbsCallBase input.program)
      (input.contractModuleTableFunctionsNatNatAbs members links selection intSelected intIds
        natSelected ids [] []) false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (natFunctions :
      ∀ op : Source.Model.NatCallOp,
        input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : input.contractModuleTableFunctionsNatNatAbs members links selection intSelected
      intIds natSelected ids [] [] declaration.name = some function) :
    CountedDropsNatAbsCallRefines input.program (members.map Input.declaration) function
      declaration code :=
by
  have empty : input.contractModuleTableFunctionsNatInt members links selection intSelected
      intIds natSelected [] [] [] =
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected := by
    rw [contractModuleTableFunctionsNatInt_nil]
    funext name
    cases input.contractModuleFunctionsNat members links selection intSelected intIds natSelected name <;>
      rfl
  have same : natAbsIntFunctions (input := input) members links selection intSelected intIds
      natSelected [] ids = input.contractModuleTableFunctionsNatNatAbs members links selection
        intSelected intIds natSelected ids [] [] := by
    funext name
    unfold natAbsIntFunctions
    rw [empty]
    rfl
  exact ready.countedDropsNatAbsIntCallRefines links linked sliced intSliced targets natSliced
    (arithSelected := []) (by simp) (same.symm ▸ callees) notExtern lines bigLets nodup externals
    (by rw [empty]; exact natFunctions) member value (by rw [same]; exact mapped)

end Closing.Input
end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- Counted body validation uses the same runtime as the composed call proof
and the external table of the checked program. -/
noncomputable def BodyProfile.natAbsCallAt (program : CheckedProgram) (globals : GlobalInfo)
    (ghost : MpzGhost) (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program
      (ContractLayer.extend (EndToEnd.Closing.Input.natAbsCallBase program ghost) ghost)
      EndToEnd.dispatcherIds EndToEnd.Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals
      ((((((EndToEnd.dataRuntimeIncludes_dispatcher program).lift _).lift _).lift _).lift _).lift _) with
    natCalls := some (.all definitionNamesNodup) }

end CertiLean.CompCert.V318.Concrete.Runtime
