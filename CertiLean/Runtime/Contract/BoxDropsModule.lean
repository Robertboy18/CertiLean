/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BoxBigResults
import CertiLean.Runtime.Contract.DropsModule

/-!
# The counted module claim with tagged boxed temporaries

These variants keep the existing counted-drops claim and module knot. The additional local
case is justified by concrete boxing, through `bigLets_of_resultsWithBoxes`; the generic
big-value checker and the original closing theorems are unchanged.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Concrete tagged boxing supplies the fourth local `BigLet` case, preserving the same
counted body relation and the existing big-result hypotheses. -/
theorem MpzGhost.Framed.countedDropsBigBodiesRefineOnWithBoxes
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true [] []
          false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          (∀ objectId ∈ countedDecIds code ++ ids code,
            objectId.name ≠ declaration.fvarId.name) ∨
            CertiLean.Runtime.bigLetValue P declaration.value = true ∨
            (∃ callee arguments, declaration.value = .fap callee arguments ∧ callee ∈ names) ∨
            ∃ sourceType sourceId, declaration.value = .box sourceType sourceId ∧
              taggedBoxType? sourceType = true)
    (results :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments → name ∈ names →
            (P.any fun d => d.name == name) = true →
              ∀ fvarId, Arg.fvar fvarId ∈ arguments.toList → fvarId ∈ ids code)
    (dropsPre : DropsPre P ids pre) :
    BodiesRefineOnEntries pre (WithCounts 0 (MpzTied ghost.headed entry))
      program runtime projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
      functions :=
  have free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body :=
    fun d member body value => ContractLine.checkCountedWith_delFree (lines d member body value)
  framed.countedDropsBodiesRefineOn checkedProgramInput callees lines
    (bigLets_of_resultsWithBoxes rfl
      ⟨fun _ _ _ _ _ step => step, fun _ _ _ _ _ step => step⟩
      (fun _ _ _ _ _ step bounded _ heap => Source.Model.Prim.bigAt step bounded heap)
      (Source.Model.prims_keepsBig.withPartialApply (GlobalInfo.ofDecls P)).call
      (Source.Model.prims_keepsBig.withPartialApply _) free bodies bigLets results)
    dropsPre (Source.Model.prims_keepsBig.withPartialApply _) free

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable {input : Input}

/-- Close the same counted module relation after the box-aware local admissibility test. -/
theorem countedDropsModuleCallRefinesOverWithBoxes {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (primitives :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P functions Source.Model.prims.call)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed) projectionIds P
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee true
              [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ P, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody P names code = true)
    (bigLets : countedBigLetsModuleWithBoxes P names = true)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsContractModuleCallRefinesOver base ghostOf input.program projectionIds P function
      declaration code :=
  countedDropsModuleCallRefinesAt_of (primitives := Source.Model.prims) callees
    (fun entry entryHeap => (framed entry entryHeap).countedDropsBigBodiesRefineOnWithBoxes
      (entry := entry) rfl (callees entry entryHeap) lines bodies
      (countedBigLetsModuleWithBoxes_sound bigLets)
      (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
        mem_countedCallIds found value_eq inModule argument)
      (countedBigArguments_dropsPre P))
    (fun entry entryHeap => (primitives entry entryHeap).entries (primsCall_outside notExtern))
    member value mapped

/-- The linked contract route retains its exact claim while admitting tagged boxed locals. -/
theorem CalleeEntryReady.countedDropsModuleCallRefinesOverWithBoxes_linked (ready : input.CalleeEntryReady)
    {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    (bigLets : countedBigLetsModuleWithBoxes (members.map Input.declaration) names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctions members links selection false intIds declaration.name =
        some function) :
    CountedDropsContractModuleCallRefinesOver (fun _ => runtime) MpzGhost.withWord input.program
      projectionIds (members.map Input.declaration) function declaration code :=
  countedDropsModuleCallRefinesOverWithBoxes MpzGhost.withWord_framed
    (fun entry entryHeap => (ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap).headed).on)
    callees lines bodies bigLets member value mapped
    (notExtern := fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)

end CertiLean.EndToEnd.Closing.Input
