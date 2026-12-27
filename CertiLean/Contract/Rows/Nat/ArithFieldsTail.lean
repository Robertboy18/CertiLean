/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Deep.SetsTail
public import CertiLean.Contract.Rows.Nat.ArithDropsTail
public import CertiLean.Contract.Rows.Nat.ArithFieldsModule

/-!
# A self tail recursive body with checked drops at projected fields and the Nat arithmetic

`Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked` is the claim
`DeepSetsNatArithModuleCallRefines` of the module of one declaration whose body may make self
tail calls (`CalleeBodyReadyWith … true [] [] true true`) and passes `deepSetsModule` at lists
`sets` of locals and depths, at the function map `Closing.Input.contractCellFunctions` with the
Clight1 bodies of the Nat arithmetic of `lean.h`, which does not map the declaration's name. Its
arguments are `deepSetsArguments` at `sets`: big numbers only at the parameters that `sets` gives
depth `0`, objects whose fields are such at depth `k + 1`, nothing at the others (an accumulator
that the body returns or stores). It is `SelfTailCallee.deepSetsCallRefinesAt` at the tie of the
headed ghost of `MpzGhost.withMalloc entry entryHeap`, as
`CalleeEntryReady.countedDropsNatArithTailCallRefines_linked` is
`SelfTailCallee.countedDropsCallRefinesAt` there, for every entry world and entry heap. It holds
for every program and every `sets`.

`Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked` is the claim
`DeepSetsContractModuleCallRefinesOver` of a module of several declarations whose bodies may make
self tail calls, at the function map `Closing.Input.contractModuleFunctionsNat`: it is
`deepSetsModuleTailsCallRefinesOver` at the headed ghost of `MpzGhost.withMalloc entry entryHeap`.
It holds for every program and every `sets`.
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

/--
**`DeepSetsNatArithModuleCallRefines` of a self tail recursive body (compiler IR → C refinement under the
contract scope).** At the premises `callees` and `line` of
`CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`, if the bodies of the names `names`
return big numbers (`bigResultBody`, `bodies`) and the module `[input.declaration]` passes
`deepSetsModule` at lists `sets` and `names` (`fields`, decided by the kernel), then `function`
refines the body from the arguments of `deepSetsArguments` at `sets` under the closed calls of the
declaration, the counts and the contracts (`DeepSetsNatArithModuleCallRefines` of the module
`[input.declaration]`).

`SelfTailCallee.deepSetsCallRefinesAt` at the tie `MpzTied` of the headed ghost
(`MpzGhost.Framed.dropsKeeps`, `MpzGhost.Framed.keepsJump`), at the source primitives, which keep
the big numbers and the heap fields (`Source.Model.prims_keepsBig`,
`Source.Model.prims_keepsBigFields`) and do not answer the declaration's name. The drops, calls
and `let`s are `deepSetsModule_sound`, `deepSetsArguments_of_calls` and
`deepSetsModule_deepFieldLets`, the calls that the function map takes
`CalleeEntryReady.cellCallsRefineAt`. It holds for every program and every `sets`.
-/
theorem CalleeEntryReady.deepSetsNatArithTailCallRefines_linked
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
    {names : List Name}
    (bodies :
      ∀ d ∈ [input.declaration], d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody [input.declaration] names code = true)
    {sets : DeepSets} (fields : deepSetsModule [input.declaration] sets names = true) :
    DeepSetsNatArithModuleCallRefines input.program [input.declaration] sets function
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
  rw [← declaration_eq] at bodyReady bodies fields cells ⊢
  rw [← code_eq] at line ⊢
  have sound := deepSetsModule_sound fields
  have free :
      ∀ d ∈ [callee.declaration], ∀ body, d.value = .code body → CertiLean.DelFree body := by
    intro d member body value
    obtain rfl := List.mem_singleton.mp member
    have same := value.symm.trans callee.value
    injection same with same
    subst same
    exact ContractLine.checkCountedWith_delFree line
  exact f.deepSetsCallRefinesAt (certified := input.programCertificate) rfl baseContext_eq
    (framed.dropsKeeps dispatcherIds entry) (ghost := MpzGhost.withMalloc entry entryHeap)
    (fun tied => tied.2) (framed.keepsJump entry) bodyReady line Source.Model.prims_keepsBig
    Source.Model.prims_keepsBigFields
    (fun _ _ _ _ primitive => f.notPrimitive (Source.Model.Prim.mem_primNames primitive))
    (deep := sets.deep) (sound.1 _ (List.mem_singleton_self _) _ callee.value)
    (fun _ found _ _ value_eq _ _ _ big evaluated =>
      deepSetsArguments_of_calls (sound.2.1 _ (List.mem_singleton_self _) _ callee.value) found
        value_eq big evaluated)
    (fun _ closedR =>
      deepSetsModule_deepFieldLets free bodies fields closedR _ (List.mem_singleton_self _) _
        callee.value)
    (fun R closedR => (cells R closedR).on)
    unmapped

/--
**The members of a module with self tail calls, checked drops, projected parameter fields and the
Nat arithmetic refine from the calls of `deepSetsArguments`.** At the premises of
`CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked` with every body certified with
self tail calls (`CalleeBodyReadyWith … true [] [] true drops` in `callees`), distinct
declaration names (`namesNodup`) and distinct parameter names in every declaration
(`parameterNamesNodup`, both decided by the kernel): the function that
`input.contractModuleFunctionsNat members links selection false intIds natSelected` gives the
name of a declaration of the module refines its body from the calls of `deepSetsArguments` at
`sets` (`DeepSetsContractModuleCallRefinesOver`). A call of the body's own name in tail position
restarts the body; any other call of a member, its own name included, is a call of the member's
function.

It is `deepSetsModuleTailsCallRefinesOver` at the frame law `MpzGhost.withMalloc_framed`, whose
primitive calls are `CalleeEntryReady.countedNatArithPrimitivesRefineAt` at the headed ghost on
every precondition (`CallsRefineAt.on`). It holds for every program, every base runtime with the
adapted `lean_is_scalar` and every `sets`.
-/
theorem CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind) {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection false intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection false intIds natSelected)
              callee true [] [] true drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (namesNodup : (members.map fun member => member.declaration.name).Nodup)
    (parameterNamesNodup :
      ∀ member ∈ members,
        (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    {sets : DeepSets}
    (fields : deepSetsModule (members.map Input.declaration) sets names = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    DeepSetsContractModuleCallRefinesOver (NatArithRun.extend base) MpzGhost.withMalloc
      input.program projectionIds (members.map Input.declaration) sets function declaration code :=
  deepSetsModuleTailsCallRefinesOver (base := NatArithRun.extend base) MpzGhost.withMalloc_framed
    (fun _ found _ other =>
      Source.eq_of_mem_of_name_eq (by rw [List.map_map]; exact namesNodup) found other)
    (fun _ _ => (ready.countedNatArithPrimitivesRefineAt links linked isScalar sliced natSliced
      notExtern).on)
    callees (List.forall_mem_map.2 parameterNamesNodup) lines bodies fields
    (List.forall_mem_map.2 notExtern) member value mapped

end Closing.Input

end CertiLean.EndToEnd
