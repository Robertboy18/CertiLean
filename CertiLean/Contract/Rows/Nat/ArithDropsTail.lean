/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsModuleTails
public import CertiLean.Contract.Counted.DropsTail
public import CertiLean.Contract.Rows.Nat.ArithDropsModule

/-!
# A self tail recursive body with checked drops and the Nat arithmetic of `lean.h`

`Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked` is the claim
`CountedDropsNatArithModuleCallRefines` of the module of one declaration whose body may make self
tail calls (`CalleeBodyReadyWith … true [] [] true true`), at the function map
`Closing.Input.contractCellFunctions` with the Clight1 bodies of the Nat arithmetic of `lean.h`,
which does not map the declaration's name: the body's calls of its own name are its self tail
calls, which restart at `_start`. It is `SelfTailCallee.countedDropsCallRefinesAt` at the tie of
the headed ghost of `MpzGhost.withMalloc entry entryHeap`, whose primitive calls are
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt`, for every entry world and entry heap
(`CalleeEntryReady.cellCallsRefineAt`: the closed calls that the function map takes refine). It
holds for every program.

`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked` is the same
claim for a module of several declarations whose bodies may make self tail calls, at the function
map `Closing.Input.contractModuleFunctionsNat` of the module, which maps each declaration's name to
its own function: `Closing.Input.countedDropsModuleTailsCallRefinesOver` at the frame law
`MpzGhost.withMalloc_framed`, for distinct declaration names and distinct parameter names. It
holds for every program.
-/

@[expose] public section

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

variable {input : Input}

/-- **The closed calls of one declaration refine at `Closing.Input.contractCellFunctions`.** At
the tie of the headed ghost of `MpzGhost.withMalloc entry entryHeap` of every entry world and entry
heap, under every call relation `R` of closed calls of the module `[input.declaration]`
(`closedR`), the calls of `R` that the function map
`input.contractCellFunctions links selection intSelected intIds
(NatArithRun.selectedFunctions natSelected) []` takes refine (`CallsRefineAt`). The map maps
neither the declaration nor, at another name, a function that `contractModuleFunctionsNat [input]`
does not map, so a closed call that the map takes is a primitive call
(`Source.closedCall_cases`), which refines by
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt`. It holds for every program. -/
theorem CalleeEntryReady.cellCallsRefineAt (ready : input.CalleeEntryReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    {R :
      Source.CallRel
        (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))}
    (closedR :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
          [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    CallsRefineAt (WithCounts 0 (MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry))
      input.program
      (ContractLayer.extend
        (NatArithRun.extend (dispatcher input.program)
          (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed)
      dispatcherIds [input.declaration]
      (input.contractCellFunctions links selection intSelected intIds
        (NatArithRun.selectedFunctions natSelected) []) R := by
  have primitives :=
    ready.countedNatArithIntPrimitivesRefineAt (members := [input]) links linked
      (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
      (fun _ member => by rw [List.mem_singleton.1 member]; exact ready.notExtern)
      (projectionIds := dispatcherIds) (ghost := (MpzGhost.withMalloc entry entryHeap).headed)
      (entry := entry)
  simp only [List.map_cons, List.map_nil] at primitives
  intro name arguments state finalState result call function mapped
  unfold contractCellFunctions at mapped
  split at mapped
  · cases mapped
  · rename_i fresh
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at fresh
    rcases Source.closedCall_cases (closedR _ _ _ _ _ call.2) with
      primitive | ⟨d, member, named, -⟩
    · have absent : moduleFunctions [input] name = none :=
        moduleFunctions_eq_none fun member found same => by
          rw [List.mem_singleton.1 found] at same
          exact fresh.1 same.symm
      exact primitives name arguments state finalState result ⟨call.1, primitive⟩
        function (by
          show ((moduleFunctions [input] name).or _).or _ = some function
          rw [absent]
          exact mapped)
    · rw [List.mem_singleton] at member
      subst member
      exact absurd named.symm fresh.1

/--
**`CountedDropsNatArithModuleCallRefines` of a self tail recursive body (compiler IR → C refinement under the
contract scope).** For every selection of contracts and list `natSelected` of kinds whose slices
are in `input.program` (`sliced`, `natSliced`) and every selection `intSelected` of `Int.ofNat`
whose slice is in `input.program` when selected (`intSliced`): if at the headed ghost of
`MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap the declaration of
`input` has a generated callee with the function `function` whose body is certified at
`counted = true`, with self tail calls and with checked drops over the function map
`input.contractCellFunctions links selection intSelected intIds
(NatArithRun.selectedFunctions natSelected) []` (`callees`), the body passes
`ContractLine.checkCountedWith true excluded checked` (`line`) and its `let`s pass
`countedBigLetsModule` at the names `bigResultNames` (`bigLets`), then `function` refines the body
from big arguments under the closed calls of the declaration, the counts and the contracts
(`CountedDropsNatArithModuleCallRefines` of the module `[input.declaration]`).

`SelfTailCallee.countedDropsCallRefinesAt` at the tie `MpzTied` of the headed ghost
(`MpzGhost.Framed.dropsKeeps`, `MpzGhost.Framed.keepsJump`), at the source primitives, which
keep the big numbers (`Source.Model.prims_keepsBig`) and do not answer the declaration's name
(`CalleeEntryReady.notExtern`). Its `let`s are `bigLets_of_results` at the bodies of
`bigResultNames` (`bigResultMembers_sound`). The function map maps neither the declaration nor,
at another name, a function that `contractModuleFunctionsNat [input]` does not map, so a closed
call that the map takes is a primitive call (`Source.closedCall_cases`), which refines by
`CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` (`CallsRefineAt.on`).
-/
theorem CalleeEntryReady.countedDropsNatArithTailCallRefines_linked
    (ready : input.CalleeEntryReady) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {function : Clight.Function}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∃ callee : GeneratedCallee input.program
            (ContractLayer.extend
              (NatArithRun.extend (dispatcher input.program)
                (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed),
          callee.declaration = input.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            callee.lowered.function = function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatArithRun.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds [input.declaration]
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
              (input.contractCellFunctions links selection intSelected intIds
                (NatArithRun.selectedFunctions natSelected) [])
              callee true [] [] true true callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith true excluded checked input.code = true)
    (bigLets :
      countedBigLetsModule [input.declaration] (bigResultNames [input.declaration]) = true) :
    CountedDropsNatArithModuleCallRefines input.program [input.declaration] function
      input.declaration input.code := by
  intro entry entryHeap
  obtain ⟨callee, declaration_eq, baseContext_eq, rfl, bodyReady⟩ := callees entry entryHeap
  have code_eq : callee.code = input.code := by
    have value := callee.value
    rw [declaration_eq, ready.value] at value
    injection value with value
    exact value.symm
  have framed := (MpzGhost.withMalloc_framed entry entryHeap).headed
  have cells := fun R closedR =>
    ready.cellCallsRefineAt links linked sliced intSliced natSliced entry entryHeap (R := R) closedR
  have unmapped :
      input.contractCellFunctions links selection intSelected intIds
        (NatArithRun.selectedFunctions natSelected) [] callee.declaration.name = none := by
    rw [declaration_eq]
    simp [contractCellFunctions]
  let f : SelfTailCallee input.program
      (ContractLayer.extend
        (NatArithRun.extend (dispatcher input.program)
          (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed) :=
    ⟨callee, declaration_eq ▸ ready.parametersNodup, declaration_eq ▸ ready.notExtern⟩
  rw [← declaration_eq] at bodyReady bigLets cells ⊢
  rw [← code_eq] at line ⊢
  have free :
      ∀ d ∈ [callee.declaration], ∀ body, d.value = .code body → CertiLean.DelFree body := by
    intro d member body value
    obtain rfl := List.mem_singleton.mp member
    have same := value.symm.trans callee.value
    injection same with same
    subst same
    exact ContractLine.checkCountedWith_delFree line
  exact f.countedDropsCallRefinesAt (certified := input.programCertificate) rfl baseContext_eq
    (framed.dropsKeeps dispatcherIds entry) (ghost := MpzGhost.withMalloc entry entryHeap)
    (fun tied => tied.2) (framed.keepsJump entry) bodyReady line Source.Model.prims_keepsBig
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (fun R closedR =>
      bigLets_of_results rfl
        (fun _ _ _ _ _ step bounded _ heap => Source.Model.Prim.bigAt step bounded heap)
        (Source.Model.prims_keepsBig.withPartialApply
          (GlobalInfo.ofDecls [callee.declaration])).call
        (Source.Model.prims_keepsBig.withPartialApply _) free
        (bigResultMembers_sound (bigResultNames_members _)) (countedBigLetsModule_sound bigLets)
        (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
          mem_countedCallIds found value_eq inModule argument)
        R closedR _ (List.mem_singleton_self _) _ callee.value)
    (fun R closedR => (cells R closedR).on)
    unmapped

/--
**`CountedDropsNatArithModuleCallRefines` of a module whose bodies may make self tail calls (claim
compiler IR → C refinement under the contract scope).** The premises of
`CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked`, with every body certified with
self tail calls (`CalleeBodyReadyWith … true [] [] true true` in `callees`), distinct declaration
names (`namesNodup`) and distinct parameter names in every declaration (`parameterNamesNodup`):
the function that `input.contractModuleFunctionsNat members links selection intSelected intIds
natSelected` gives the name of a declaration of the module refines its body from big arguments
under the closed calls of the module, the counts and the contracts. A call of the body's own name
in tail position restarts the body; any other call of a member, its own name included, is a call
of the member's function.

It is `countedDropsModuleTailsCallRefinesOver` at the frame law `MpzGhost.withMalloc_framed`,
whose primitive calls are `CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` at the headed
ghost (`CallsRefineAt.on`), at the names `bigResultNames` of the module, whose bodies return big
numbers (`bigResultMembers_sound`). It holds for every program.
-/
theorem CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatArithRun.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatArithRun.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected)
              callee true [] [] true true callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (namesNodup : (members.map fun member => member.declaration.name).Nodup)
    (parameterNamesNodup :
      ∀ member ∈ members,
        (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith true excluded checked code = true)
    (bigLets :
      countedBigLetsModule (members.map Input.declaration)
        (bigResultNames (members.map Input.declaration)) = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    CountedDropsNatArithModuleCallRefines input.program (members.map Input.declaration) function
      declaration code :=
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact namesNodup
  countedDropsModuleTailsCallRefinesOver MpzGhost.withMalloc_framed
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (fun _ _ => (ready.countedNatArithIntPrimitivesRefineAt links linked
      (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
      notExtern).on)
    callees
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact parameterNamesNodup entry entryMember)
    lines (bigResultMembers_sound (bigResultNames_members _)) bigLets
    (fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember)
    member value mapped

/-- A body certified with self tail calls gives the premise `callees` of
`CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`: the callee
`CalleeEntryReady.calleeWith` of the input, as in `CalleeEntryReady.countedCallee`, whose body is
certified at `counted = true`, with self tail calls and at any `drops` over any function map
(`bodyReady`), and whose function is the function of the input. -/
theorem CalleeEntryReady.countedTailCallee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) true [] []
        true drops input.code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      callee.lowered.function = input.function ∧
      CalleeBodyReadyWith input.programCertificate program runtime projectionIds P primitives
        functions callee true [] [] true drops callee.code :=
  ⟨ready.calleeWith body program runtime partialApplicationsReady, rfl, rfl, rfl, bodyReady⟩

end Closing.Input

end CertiLean.EndToEnd
