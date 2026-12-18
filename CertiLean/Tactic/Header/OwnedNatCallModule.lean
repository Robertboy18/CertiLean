/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Header.NatCallDropsModule
import CertiLean.Tactic.Certify.ArrayTie
import CertiLean.Tactic.Certify.ContractArray
import CertiLean.Runtime.Contract.CountedOwnedClaim

/-!
# The contract module route at the owned-locals flow, with the Nat arithmetic and the `Nat` table

* `TableCallsRefineAt.of_undefined`: the calls of a table refine in every program that defines no
  C function at the identifier of the C name of an operation of the table, since no `let` of a
  function of the program calls one as an extern.
* `Closing.Input.contractModuleFunctionsNat_arrayOp`: the premise `notArray` of the claim below,
  for every function map of the contract module route with the Nat arithmetic whose declaration,
  members and links have no name of the `Array` table.
* `Closing.Input.OwnedNatCallModuleCallRefines`: the claim, `ContractModuleCallRefinesOnPrims` at
  the entry precondition of the owned-locals flow at the costs of the module.
* `Closing.Input.CalleeEntryReady.ownedNatCallModuleCallRefines_linked`: every member of a module
  whose callees are certified over `NatExternal.extend (dispatcher program)` and whose bodies pass
  the owned-locals flow checks refines its body over the closed calls of the module at the source
  primitives with the `Array` and the `Nat` calls, from the calls of
  `OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)`, in every program that
  defines no operation of the `Array` table. It is `Closing.Input.ownedModuleCallRefinesChecked`
  at the frame law `MpzGhost.withMalloc_framed`, with the primitive calls and the calls of the
  `Nat` table of `CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`.

Every result holds for every program and every module.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- **No call of a table in a program without its C functions.** In every program that has no
definition of a C function at the identifier of the C name `T.symbol op` of an operation `op` of
the table `T` (`undefined`), `TableCallsRefineAt` holds at every invariant, call relation and
admission `accepts`: a `let` that calls an operation as a standard extern names the definition of
the program at that identifier (`ErasedExternCallLet`). -/
theorem TableCallsRefineAt.of_undefined {Op : Type} {T : Source.Model.CallTable Op}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function}
    {R : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {accepts : Op → List (Lean.Compiler.LCNF.Param .impure) → Prop}
    (undefined :
      ∀ (op : Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier (T.symbol op) = some identifier →
          (identifier, .function fundef) ∉ program.input.definitions) :
    TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
      accepts := by
  intro _ call op _ symbol
  exact absurd call.member
    (undefined op call.identifier call.fundef (symbol ▸ call.identifierResolution))

end CertiLean.CompCert.V318.Concrete.Runtime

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

/-- The function map of the contract module route with the Nat arithmetic maps no operation of the
`Array` table when neither the declaration (`notOwn`), nor a member (`notMember`), nor a link
(`unlinked`, a Boolean test) has the name of one, for every selection and both values of
`intSelected` (`contractModuleFunctionsNat_eq_none`, `contractSources_arrayOp`,
`selectedFunctions_arrayOp`): the premise `notArray` of
`CalleeEntryReady.ownedNatCallModuleCallRefines_linked`. -/
theorem contractModuleFunctionsNat_arrayOp {members : List Input}
    {links : List (Name × Clight.Function)} {selection : ContractSelection} {intSelected : Bool}
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (notOwn : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (notMember : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (unlinked : (Source.Model.ArrayOp.all.all fun op => (links.lookup op.name).isNone) = true)
    (op : Source.Model.ArrayOp) :
    input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
      op.name = none :=
  have named : op.name ∈ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name :=
    List.mem_map.mpr ⟨op, Source.Model.ArrayOp.mem_all op, rfl⟩
  contractModuleFunctionsNat_eq_none
    (Bool.and_eq_true_iff.mpr ⟨contractSources_arrayOp op,
      decide_eq_true (by cases op <;> decide +kernel)⟩)
    (fun same => notOwn (same ▸ named))
    (fun other otherMem same => notMember other otherMem (same ▸ named))
    (Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp unlinked op (Source.Model.ArrayOp.mem_all op)))
    (selectedFunctions_arrayOp natSelected op)

/-- The claim of the members of a module at the owned-locals flow, with the Nat arithmetic and the
calls of the table of the exported `Nat` runtime functions: `ContractModuleCallRefinesOnPrims` at
the source primitives with the `Array` and the `Nat` calls, the entry precondition
`OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)` of the costs `costs`, the
runtime `NatExternal.extend (dispatcher program)`, the ghost `MpzGhost.withMalloc` and the
identifiers `dispatcherIds`. -/
def OwnedNatCallModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (costs : Name → Nat) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ContractModuleCallRefinesOnPrims Source.Model.prims.withArrayCalls.withNatCalls
    (OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P))
    (NatExternal.extend (dispatcher program)) MpzGhost.withMalloc program dispatcherIds P function
    declaration code

/--
**The members of a module at the owned-locals flow with the Nat arithmetic and calls of the `Nat`
table refine from the entry premises of the ownership contract.**

At the premises of `CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked` without the big
numbers (the callees certified over `NatExternal.extend (dispatcher input.program)` at any
`drops`, the checked lines, the externals of the table, a function map without the names of the
table), for a module with distinct names (`namesNodup`) and distinct parameter names
(`parameterNamesNodup`), whose bodies pass `ownedFlowCheck` at the flags of the module with the
result `costs d.name` (`flowsChecked`) and `OwnedFlow.callTypesCheck` in the context of the
function section at the declaration (`callsTyped`), a function map without the names of the
`Array` table (`notArray`), in a program that defines no operation of the `Array` table
(`arraysUndefined`, the Boolean test `definesOps`): the function that the map gives the name of a
declaration of the module refines its body over the closed calls of the module at the source
primitives with the `Array` and the `Nat` calls, from the calls of
`OwnedFlow.CallPre (OwnedFlow.flagsOf P costs) (OwnedFlow.objectsOf P)`
(`ContractModuleCallRefinesOnPrims`).

It is `ownedModuleCallRefinesChecked` at the frame law `MpzGhost.withMalloc_framed`. The primitive
calls are `CalleeEntryReady.countedNatArithIntPrimitivesRefineAt` over the larger runtime
(`NatExternal.callsRefineAt_extend`); the calls of the `Nat` table refine by
`NatExternal.natCallsRefineAtOver` over the primitives with the `Array` calls, whose calls of a name
of the table are calls of the primitives (`NatCallOp.call_of_withArrayCalls`); the calls of the
`Array` table have no `let` (`TableCallsRefineAt.of_undefined`, `definesOps_iff`). It holds for
every program and every module.
-/
theorem CalleeEntryReady.ownedNatCallModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind) {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (NatExternal.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend
                (NatExternal.extend (dispatcher input.program)
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed) dispatcherIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection intSelected intIds
                natSelected)
              callee true [] [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (namesNodup : ((members.map Input.declaration).map (·.name)).Nodup)
    (parameterNamesNodup :
      ∀ d ∈ members.map Input.declaration, (d.params.toList.map (·.fvarId.name)).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (costs : Name → Nat)
    (flowsChecked :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ∃ fuel, ownedFlowCheck (OwnedFlow.flagsOf (members.map Input.declaration) costs) fuel
          (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
            (d.params.toList.map (·.fvarId)))
          code = some (costs d.name))
    (callsTyped :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        OwnedFlow.callTypesCheck
          { input.resolved.context input.runtime with
            currentFunction := d.name
            currentParameters := d.params }
          (fun callee =>
            ((members.map Input.declaration).find? (·.name == callee)).map (·.params.toList))
          (OwnedFlow.objectsOf (members.map Input.declaration)) code = true)
    (nodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externals : NatExternal.Externals input.program)
    (arraysUndefined : Tactic.Certify.ArrayCall.definesOps (fun _ => true) input.program = false)
    (natFunctions :
      ∀ op : Source.Model.NatCallOp,
        input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          op.name = none)
    (notArray :
      ∀ op : Source.Model.ArrayOp,
        input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
          op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection intSelected intIds natSelected
        declaration.name = some function) :
    OwnedNatCallModuleCallRefines input.program (members.map Input.declaration) costs function
      declaration code := by
  have notExternal : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames :=
    fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember
  have undefined :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∉ input.program.input.definitions :=
    fun op identifier fundef named defined =>
      Bool.false_ne_true (arraysUndefined.symm.trans
        (Tactic.Certify.ArrayCall.definesOps_iff.mp ⟨op, rfl, identifier, fundef, named, defined⟩))
  refine ownedModuleCallRefinesChecked MpzGhost.withMalloc_framed callees namesNodup
    parameterNamesNodup lines costs flowsChecked callsTyped natFunctions
    (fun _ _ _ _ _ _ => TableCallsRefineAt.of_undefined undefined) ?_
    (fun _ _ => (NatExternal.callsRefineAt_extend
      (ready.countedNatArithIntPrimitivesRefineAt links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced intSliced natSliced
        notExtern)).on)
    notExternal notArray member value mapped
  intro _ _ _ closed _ _
  exact NatExternal.natCallsRefineAtOver
    (q := (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls (members.map Input.declaration))).withArrayCalls)
    NatExternal.CallInvariant.withCounts (NatExternal.includesOf_extend _ _)
    (NatExternal.defines_of_externals nodup externals)
    (fun op _ _ _ _ stuck withArrays => stuck (op.call_of_withArrayCalls withArrays)) closed

end Closing.Input

end CertiLean.EndToEnd
