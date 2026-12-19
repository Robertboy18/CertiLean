/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Header.NatAbsDropsTables
import CertiLean.Runtime.Contract.MarkedWarm

/-! # Marked arithmetic and absolute values at both static tables -/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- Counted calls with absolute values require numeric arguments only at
positions the body drops or passes to marked positions in a callee. -/
def CountedMarkedNatAbsTables (marks : Name → Option (List Nat)) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher program) ghost) ghost)
    MpzGhost.withMalloc program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/-- Marked call positions account for returning a numeric helper result even
when the caller drops it and the helper reads a warmed cell. -/
theorem CalleeEntryReady.countedMarkedNatAbsTables
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {ids : NatAbsClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {compareIds : NatCompareClight.Identifiers}
    (targets : NatAbs.Targets input.program ids boxIds compareIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind) {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatAbs.extend
                  (IntArithRun.extend (dispatcher input.program)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
                  arithSelected ids pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (NatAbs.extend
                    (IntArithRun.extend (dispatcher input.program)
                      (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
                  arithSelected ids pointers cells)
                callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name} {marks : Name → Option (List Nat)}
    (marked :
      markedWarmModule (members.map Input.declaration) (pointers.map (·.1) ++ cells.map (·.1))
        names marks = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatAbs members links selection intSelected intIds
        arithSelected ids pointers cells declaration.name = some function) :
    CountedMarkedNatAbsTables marks input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  have sound := markedWarmModule_sound marked
  countedDropsTablesWarmOn_of
    (base := fun ghost => NatAbs.extend (IntArithRun.extend (dispatcher input.program) ghost) ghost)
    MpzGhost.withMalloc_framed
    (functions := input.contractModuleTableFunctionsNatAbs members links selection intSelected
      intIds arithSelected ids pointers cells)
    (fun _ => rfl) undeclared callees notExtern lines value
    (warmBigLetsModuleAt_bigLet sound.1 sound.2.1 sound.2.2.1 sound.2.2.2
      (fun d dMember body isBody =>
        ContractLine.checkCountedWith_delFree (lines d dMember body isBody))
      fun _ => mem_names_of_tablesStored)
    (countedBigArgumentsAt_dropsPre sound.2.2.1)
    (ready.natAbsTableCalls links linked sliced intSliced targets arithSliced notExtern)
    valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd
