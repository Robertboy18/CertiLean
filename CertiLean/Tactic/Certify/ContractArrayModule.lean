/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.BigResults
import CertiLean.Tactic.Certify.ReadTie
import CertiLean.Tactic.Header.NatArithCountedModule
import CertiLean.Tactic.Header.NatArithDropsHeader

/-!
# The contract module route with checked drops and reads of the `Array` table

A body that reads the `Array` table, calls the Nat arithmetic of `lean.h` (`Nat.mod` included)
and releases its temporaries (`dec y` of a `let y := ...`, at `drops = true`) needs the counts,
the tie of the ghost and the read tie of the array route at once
(`ArrayCall.ReadTie.moduleCallRunOn`). This file gives the claim and its proof for every module:

* `EndToEnd.CountedContractArrayModuleCallRefinesOver`: the claim at the source model with the
  `Array` calls and the closed calls of the module, from big arguments at the dropped parameters
  (`countedBigArguments`), under `WithCounts 0 (MpzTied ghost entry ∧ ReadTie (StringsDefined
  program))` at the headed ghost of `MpzGhost.withMalloc entry entryHeap`, at the runtime
  `contractArrayRuntimeOver base ghost`; `EndToEnd.CountedContractArrayModuleCallRefines` is it at
  `dispatcher` and `dispatcherIds`, and `EndToEnd.HeaderCountedContractArrayModuleCallRefines` at
  the data runtime layers of the inline-closure header.
* `BodyProfile.headerArrayDrops`: the profile of its members at the inline-closure header,
  `BodyProfile.headerDropsOver` (the header's `lean_dec`) with the callees of the `Array` table.
* `Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked`: the claim for
  every module whose bodies pass `ContractLine.checkCountedWith drops` and `immediateBigLets`, over
  every base runtime with the adapted `lean_is_scalar`, every selection of contracts and every
  selection of kinds of the Nat arithmetic whose slices are in the program. The calls of the
  modeled externs are `CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd` at the read tie
  (`ArrayCall.ReadTie.natArithKeeps`), the big lets `BigLet.of_immediateBigLets`. The contract
  module route states both claims by it: `EndToEnd.CountedContractArrayModuleCallRefines` at the
  `lean_is_scalar` layer of `dataRuntimeIncludes_dispatcher`, and
  `EndToEnd.HeaderCountedContractArrayModuleCallRefines` at that of
  `DataRuntimeIncludes.dataRuntime`.

It holds for every program.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined arrayEntries)

/-- The claim of the contract module route with checked drops and reads of the `Array` table over
the base runtime `base`: for every entry world `entry` and entry heap `entryHeap`, every
terminating run of the body `code` of `declaration` at the source model with the `Array` calls
whose calls of a declaration of `P` run its body (`Primitives.closeCalls P`), from a state whose
arguments are big numbers at the parameters that the body drops or passes to a call of `P`
(`countedBigArguments P declaration.name`), is a `ClightCallRunAt` of `function` under the counts,
the tie of the headed ghost `(MpzGhost.withMalloc entry entryHeap).headed` and the read tie at
`StringsDefined program`, at the runtime `contractArrayRuntimeOver base` of that ghost and the
projection identifiers `projectionIds`. -/
def CountedContractArrayModuleCallRefinesOver (base : Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    countedBigArguments P declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt (WithCounts 0 fun allocation state memory =>
        MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry allocation state memory ∧
          ReadTie (StringsDefined program) allocation state memory)
      program (contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- `CountedContractArrayModuleCallRefinesOver` at the runtime of the closed theorems
`dispatcher program` and `dispatcherIds`: the claim of a module with checked drops, contract
calls, the Nat arithmetic and reads of the `Array` table. -/
def CountedContractArrayModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedContractArrayModuleCallRefinesOver (dispatcher program) program dispatcherIds P function
    declaration code

/-- `CountedContractArrayModuleCallRefinesOver` at the data runtime layers over `dispatcherBase`
at the generated-main projection identifiers: the claim of a module with checked drops, contract
calls, the Nat arithmetic and reads of the `Array` table at the inline-closure header. -/
def HeaderCountedContractArrayModuleCallRefines (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedContractArrayModuleCallRefinesOver
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    program Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

/-- The profile of the members of `HeaderCountedContractArrayModuleCallRefines`, whose bodies
decrement objects and call operations of the `Array` table at the inline-closure header (`inline`):
`BodyProfile.headerDropsOver input inline globals` at `headerContractArrayRuntime input.program
ghost` (the data layers of `DataRuntimeIncludes.dataRuntime` lifted), with the callees of the table
of the program (`ArrayCallees.ofNodup`), so that its `arrayCall` node checks the calls of the
table. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerArrayDrops
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program (headerContractArrayRuntime input.program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerDropsOver input inline globals
      ((DataRuntimeIncludes.dataRuntime _ _ _).lift _) with
    arrayCallees := some (ArrayCallees.ofNodup input.program definitionNamesNodup) }

namespace Closing.Input

variable {input : Input}

/--
**The members of a module with checked drops, contract calls, the Nat arithmetic and reads of the
`Array` table refine from big arguments.**

For every base runtime `base` with the adapted `lean_is_scalar` (`isScalar`), every selection of
contracts and list `natSelected` of kinds of the Nat arithmetic (`Nat.mod` included) whose slices
are in `input.program` (`sliced`, `natSliced`), links that name no operation of the table
(`unlinked`), a program whose definitions at the operations are the externals of the table
(`externals`) and that defines no operation of the table other than the reads (`changes`), and
every module `members` that declares no modeled extern and no operation of the table
(`notExtern`, `notArray`, `membersNotArray`): if at the headed ghost of
`MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap every declaration of the
module has a generated callee whose body is certified at `counted = true` and `drops` over
`input.contractModuleFunctionsNat members links selection false intIds natSelected` (`callees`),
every body passes `ContractLine.checkCountedWith drops excluded checked` (`lines`) and
`immediateBigLets` at the destinations that it drops or passes to a call of the module
(`bigLets`), then the function that the map gives the name of a declaration of the module refines
its body (`CountedContractArrayModuleCallRefinesOver`). It is `ArrayCall.ReadTie.moduleCallRunOn`
at the frame law `MpzGhost.withMalloc_framed`, the runtime `contractArrayRuntimeOver base`, which
includes the contracts of the registry, of `arrayEntries` and of `Contract.NatArith.family`
(`ContractLayer.includesOf_union`), the precondition `countedBigArguments` (its law
`countedBigArguments_dropsPre`), the big lets `BigLet.of_immediateBigLets`, the bodies without
`del` (`ContractLine.checkCountedWith_delFree`), and the calls of the modeled externs
`CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd` at the read tie
(`ArrayCall.ReadTie.natArithKeeps`) and the headed ghost (`MpzGhost.mallocHeaded_route`). It holds
for every program.
-/
theorem CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (unlinked : ∀ op : Source.Model.ArrayOp, links.lookup op.name = none)
    {base : Runtime.Interface} (isScalar : IsScalarRuntimeLayer.Includes base)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {nodup : (input.program.input.definitions.map Prod.fst).Nodup}
    (externals : (ArrayCallees.ofNodup input.program nodup).Externals)
    (changes :
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.keptOp op)
        input.program = false)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (membersNotArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctionsNat members links selection false intIds natSelected
                d.name = some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctionsNat members links selection false intIds natSelected)
              callee true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (bigLets :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        immediateBigLets (members.map Input.declaration)
          (countedDecIds code ++ countedCallIds (members.map Input.declaration) code) code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    CountedContractArrayModuleCallRefinesOver base input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed big bound execution
  have union := ContractLayer.includesOf_union
    (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
    base (MpzGhost.withMalloc entry entryHeap).headed
  have unmapped (op : Source.Model.ArrayOp) :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        op.name = none := by
    obtain ⟨⟨⟨⟨comparison, ofNat⟩, intOfNat⟩, ofInt⟩, ofBitVec⟩ := by
      simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] using
        contractSources_arrayOp op
    have absent : moduleFunctions members op.name = none :=
      moduleFunctions_eq_none fun member mem named => membersNotArray member mem
        (named ▸ List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))
    simp only [contractModuleFunctionsNat, contractModuleFunctions, absent, contractFunctionsTied,
      contractFunctions, Contract.NatComparison.functions, Contract.OfNat.functions,
      Contract.OfNat.ofIntFunctions, Contract.OfBitVec.ofBitVecFunctions, Bool.cond_true,
      Bool.cond_false, comparison, ofNat, intOfNat, ofInt, ofBitVec, Option.filter_none,
      Option.map_none, (ready.functions_unmapped notArray).2 op, unlinked op,
      selectedFunctions_arrayOp natSelected op, Option.or_none]
  have length : ∀ d ∈ members.map Input.declaration, ∀ function,
      input.contractModuleFunctionsNat members links selection false intIds natSelected d.name =
          some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length := fun d found _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees entry entryHeap d found
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  exact ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound)
    (length declaration member function mapped)
    (Tactic.Certify.ArrayCall.ReadTie.moduleCallRunOn (MpzGhost.withMalloc_framed entry entryHeap)
      (entry := entry) (ids := countedCallIds (members.map Input.declaration))
      (pre := countedBigArguments (members.map Input.declaration)) rfl
      (callees entry entryHeap) lines
      (union.mono fun _ found => List.mem_append_left _ (List.mem_append_right _ found))
      externals.defines changes
      (fun _ closed d found code value _ declarationFound =>
        CertiLean.Runtime.BigLet.of_immediateBigLets rfl rfl (bigLets d found code value) closed
          declarationFound)
      (countedBigArguments_dropsPre _)
      (fun d found body bodyValue =>
        ContractLine.checkCountedWith_delFree (lines d found body bodyValue))
      (ready.countedNatArithPrimitivesRefineAtAnd links linked (isScalar.lift _) sliced natSliced
        notExtern (intIds := intIds) (entry := entry)
        (ghost := (MpzGhost.withMalloc entry entryHeap).headed)
        (runtime := contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
        (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _ found))
        (union.mono fun _ found => List.mem_append_right _ found)
        (Tactic.Certify.ArrayCall.ReadTie.natArithKeeps _))
      (fun _ found => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
        exact notExtern other otherMem)
      unmapped member value mapped arguments state entryState result bodyState typed big bound
      execution)

end Closing.Input

end CertiLean.EndToEnd
