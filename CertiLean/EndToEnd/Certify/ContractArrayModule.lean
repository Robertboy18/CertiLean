/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Results
public import CertiLean.Contract.Counted.DropsModuleTails
public import CertiLean.Contract.Marked.Module
public import CertiLean.Contract.Rows.Nat.ArithCountedModule
public import CertiLean.Contract.Rows.Nat.ArithDropsHeader
public import CertiLean.Contract.Rows.Nat.CallDropsModule
public import CertiLean.EndToEnd.Certify.ArraySelfTail
public import CertiLean.EndToEnd.Certify.ReadTie

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The contract module route with checked drops and reads of the `Array` table

A body that reads the `Array` table, calls the Nat arithmetic of `lean.h` (`Nat.mod` included)
and releases its temporaries (`dec y` of a `let y := ...`, at `drops = true`) needs the counts,
the tie of the ghost and the read tie of the array route at once
(`ArrayCall.ReadTie.moduleCallRunOn`). This file gives the claim and its proof for every module:

* `EndToEnd.CountedContractArrayModuleCallRefinesOver`: the claim at the source model with the
  `Array` calls and the closed calls of the module, from big arguments at the parameters that a
  body drops or passes at a marked position (`countedBigArgumentsAt`), under
  `WithCounts 0 (MpzTied ghost entry ∧ ReadTie (StringsDefined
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
  `DataRuntimeIncludes.dataRuntime`. It is the instance at `tails = false` of
  `Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked`, which
  also takes bodies certified at `tails = true`, whose self calls in tail position restart the
  body (`BodyProfile.checkSelfTails`), in a module of distinct names whose declarations have
  parameters of distinct names (`nodups`): their claim is
  `ArrayCall.ReadTie.moduleTailsCallRunOn`, the members claim
  `SelfTailCallee.countedDropsMembersArrayCallRefinesAtCalls` at the read tie, whose jumps keep
  it (`ArrayCall.ReadTie.keepsJump`).

It holds for every program.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The read tie survives a step that keeps the heap: `GatedRouteTieAt.keepsJump` at the
uncounted count and `thunks := True` (`RouteTieAt.eq_gated`). -/
theorem ReadTie.keepsJump {reading : ObjectReading} (strings : Prop) :
    KeepsJump (ReadTie strings) := by
  show KeepsJump (RouteTieAt (fun _ => .uncounted) strings)
  rw [RouteTieAt.eq_gated]
  exact GatedRouteTieAt.keepsJump _ strings True

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}

/-- **The members of a module of self tail bodies with checked drops and `Array` calls refine under
the read tie, from callees.** The analog of `ReadTie.moduleCallRunOn` for bodies certified at
`selfTails = true`, at distinct names (`unique`) and parameters of distinct names
(`parameterNamesNodup`), from a precondition of the drops (`dropsPre`): the self tail callees are
`exists_preimages` of the callees, and their claim is
`SelfTailCallee.countedDropsMembersArrayCallRefinesAtCalls` at the source primitives, the calls
`Source.Model.prims.withArrayCalls.call` and the tie `MpzTied ghost.headed entry ∧ ReadTie
(StringsDefined program)` of a framed ghost. The laws of the drops are `DropsKeeps.and` of
`MpzGhost.Framed.dropsKeeps` and `ReadTie.dropsKeeps`, the jumps `KeepsJump.and` of
`MpzGhost.Framed.keepsJump` and `ReadTie.keepsJump`, the calls of the `Array` table
`ReadTie.tableCallsRefineAt_of_reads` (owned reads included), and the `Nat` table is not called
(`NatCallOp.call_of_withArrayCalls`). The calls of the module that are not its own refine by
`primitiveRuns`, and a call of the `Array` table has no function (`notArray`). It holds for every
program and every such module. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.ReadTie.moduleTailsCallRunOn
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (unique : ∀ d ∈ P, ∀ e ∈ P, d.name = e.name → d = e)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions callee
          true [] [] true drops callee.code)
    (parameterNamesNodup :
      ∀ d ∈ P, (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {tables : MpzGhost} (includes : ContractLayer.IncludesOf arrayEntries runtime tables)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = CertiLean.Tactic.Certify.ArrayCall.callee op)
    (changes : definesOps (fun op => !readOp op) program = false)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (dropsPre : DropsPre P ids pre)
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet
              { Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P) with call := R }
              (countedDecIds code ++ ids code) declaration)
    (primitiveRuns :
      CallsRefineAt
        (WithCounts 0 fun allocation state memory =>
          MpzTied ghost.headed entry allocation state memory ∧
            ReadTie (StringsDefined program) allocation state memory)
        program runtime projectionIds P functions Source.Model.prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      pre declaration.name arguments state →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.closeCalls P))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt
        (WithCounts 0 fun allocation state memory =>
          MpzTied ghost.headed entry allocation state memory ∧
            ReadTie (StringsDefined program) allocation state memory)
        program runtime projectionIds function (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  obtain ⟨fs, rfl, each⟩ :=
    CertiLean.EndToEnd.exists_preimages
      (f := fun g : SelfTailCallee program runtime => g.callee.declaration)
      (p := fun g =>
        g.callee.baseContext = resolved.context runtimeBoundary ∧
          functions g.callee.declaration.name = some g.callee.lowered.function ∧
          CalleeBodyReadyWith certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions g.callee true
            [] [] true drops g.callee.code)
      (fun d found => by
        obtain ⟨callee, rfl, baseContext_eq, lookup, ready⟩ := callees d found
        exact ⟨⟨callee, parameterNamesNodup _ found, notExtern _ found⟩, rfl, baseContext_eq,
          lookup, ready⟩)
  obtain ⟨g, gMember, rfl⟩ := List.mem_map.1 member
  have function_eq : function = g.callee.lowered.function :=
    Option.some.inj (mapped.symm.trans (each g gMember).2.1)
  subst function_eq
  have code_eq : code = g.callee.code := by
    have same := value.symm.trans g.callee.value
    injection same
  subst code_eq
  exact SelfTailCallee.countedDropsMembersArrayCallRefinesAtCalls fs
    (fun d found _ hMember named => unique d found _ (List.mem_map_of_mem hMember) named)
    checkedProgramInput (fun g' found => (each g' found).1)
    ((framed.headed.dropsKeeps projectionIds entry).and (ReadTie.dropsKeeps _ projectionIds))
    (fun tied => tied.1.2) (KeepsJump.and (framed.headed.keepsJump entry) (ReadTie.keepsJump _))
    (functions := fun _ => functions) (drops := fun _ => drops)
    (fun g' found => (each g' found).2.2)
    (checked := fun _ => checked) (excluded := fun _ => excluded)
    (fun g' found => lines _ (List.mem_map_of_mem found) _ g'.callee.value)
    dropsPre Source.Model.prims_keepsBig (calls := Source.Model.prims.withArrayCalls.call)
    (fun _ _ _ _ _ call => Or.inl call)
    (fun g' found _ _ _ _ call => by
      rcases call with primitive | ⟨op, named, _⟩
      · exact g'.notPrimitive (Source.Model.Prim.mem_primNames primitive)
      · exact nomatch ((each g' found).2.1.symm.trans (named ▸ notArray op) : some _ = none))
    Source.Model.prims_keepsBig.withArrayCalls.call
    (fun R closedR g' found => bigLets R closedR _ (List.mem_map_of_mem found) _ g'.callee.value)
    (fun R closedR _ _ name arguments state finalState result typed function lookup =>
      Or.elim (Source.closedCall_cases (closedR _ _ _ _ _ typed.2.1))
        (fun call => Or.elim call
          (fun primitive =>
            CallsRefineAt.on (pre := pre) primitiveRuns name arguments state
              finalState result ⟨typed.1, primitive⟩ function lookup)
          (fun called => by
            obtain ⟨op, named, _⟩ := called
            subst named
            exact nomatch (lookup.symm.trans (notArray op) : some _ = none)))
        (fun ⟨d, found, named, _⟩ => absurd named (typed.2.2 d found)))
    (fun _ closedR _ _ =>
      ⟨ReadTie.tableCallsRefineAt_of_reads (framed.headed.keepsIncrementZero entry) includes
        defines closedR changes,
        TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
          (fun op _ _ _ _ call => Source.Model.NatCallOp.call_of_withArrayCalls op call) closedR⟩)
    (fun _ _ _ _ _ _ _ _ _ _ call => call)
    (fun _ _ h hMember _ lookup => Option.some.inj (lookup.symm.trans (each h hMember).2.1))
    g gMember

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
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined arrayEntries)

/-- The claim of the contract module route with checked drops and reads of the `Array` table over
the base runtime `base`: for every entry world `entry` and entry heap `entryHeap`, every
terminating run of the body `code` of `declaration` at the source model with the `Array` calls
whose calls of a declaration of `P` run its body (`Primitives.closeCalls P`), from a state whose
arguments are big numbers at the parameters that the body drops or passes to a call at a position
that the marking `marks` gives (`countedBigArgumentsAt P marks declaration.name`; at `memberMarks P`
every position of a call of `P`, `countedBigArgumentsAt_memberMarks`), is a `ClightCallRunAt` of
`function` under the counts,
the tie of the headed ghost `(MpzGhost.withMalloc entry entryHeap).headed` and the read tie at
`StringsDefined program`, at the runtime `contractArrayRuntimeOver base` of that ghost and the
projection identifiers `projectionIds`. -/
def CountedContractArrayModuleCallRefinesOver (marks : Name → Option (List Nat))
    (base : Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    countedBigArgumentsAt P marks declaration.name arguments state →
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
def CountedContractArrayModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  CountedContractArrayModuleCallRefinesOver marks (dispatcher program) program dispatcherIds P
    function declaration code

/-- `CountedContractArrayModuleCallRefinesOver` at the data runtime layers over `dispatcherBase`
at the generated-main projection identifiers: the claim of a module with checked drops, contract
calls, the Nat arithmetic and reads of the `Array` table at the inline-closure header. -/
def HeaderCountedContractArrayModuleCallRefines (marks : Name → Option (List Nat))
    (program : CheckedProgram) (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedContractArrayModuleCallRefinesOver marks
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

/--
**The members of a module with checked drops, contract calls, the Nat arithmetic and reads of the
`Array` table refine from big arguments.**

For every base runtime `base` with the adapted `lean_is_scalar` (`isScalar`), every selection of
contracts and list `natSelected` of kinds of the Nat arithmetic (`Nat.mod` included) whose slices
are in `input.program` (`sliced`, `natSliced`), links that name no operation of the table
(`unlinked`), a program whose definitions at the operations are the externals of the table
(`externals`) and that defines no operation of the table other than the reads and the owned
reads `getInternal`, `uget`, `getBang` and `thunkGet` (`changes`, `ArrayCall.readOp`), and
every module `members` that declares no modeled extern and no operation of the table
(`notExtern`, `notArray`, `membersNotArray`): if at the headed ghost of
`MpzGhost.withMalloc entry entryHeap` of every entry world and entry heap every declaration of the
module has a generated callee whose body is certified at `counted = true`, `tails` and `drops` over
`input.contractModuleFunctionsNat members links selection false intIds natSelected` (`callees`),
every body passes `ContractLine.checkCountedWith drops excluded checked` (`lines`) and
`immediateBigLets` at the destinations that it drops or passes at a position of the marking `marks`
(`bigLets`), which is closed for the module (`closed`, decided by the kernel), then the function
that the map gives the name of a declaration of the module refines its body (`CountedContractArrayModuleCallRefinesOver`). At `tails = true` the module has distinct
names and parameters of distinct names (`nodups`). It is `ArrayCall.ReadTie.moduleCallRunOn`, at
`tails = true` `ArrayCall.ReadTie.moduleTailsCallRunOn`,
at the frame law `MpzGhost.withMalloc_framed`, the runtime `contractArrayRuntimeOver base`, which
includes the contracts of the registry, of `arrayEntries` and of `Contract.NatArith.family`
(`ContractLayer.includesOf_union`), the precondition `countedBigArgumentsAt` at the marking (its law
`countedBigArgumentsAt_dropsPre`), the big lets `BigLet.of_immediateBigLets`, the bodies without
`del` (`ContractLine.checkCountedWith_delFree`), and the calls of the modeled externs
`CalleeEntryReady.countedNatArithPrimitivesRefineAtAnd` at the read tie
(`ArrayCall.ReadTie.natArithKeeps`) and the headed ghost (`MpzGhost.mallocHeaded_route`). It holds
for every program.
-/
theorem CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked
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
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.readOp op)
        input.program = false)
    (notArray : input.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (membersNotArray : ∀ member ∈ members,
      member.declaration.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name)
    {drops tails : Bool}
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
              callee true [] [] tails drops callee.code)
    (nodups :
      tails = true → (members.map fun member => member.declaration.name).Nodup ∧
        ∀ member ∈ members,
          (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {marks : Name → Option (List Nat)}
    (closed : closedMarks (members.map Input.declaration) marks = true)
    (bigLets :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        immediateBigLets (members.map Input.declaration)
          (countedDecIds code ++ countedCallIdsAt marks code) code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    CountedContractArrayModuleCallRefinesOver marks base input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed big bound execution
  have union := ContractLayer.includesOf_union
    (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
    base (MpzGhost.withMalloc entry entryHeap).headed
  have unmapped := contractModuleFunctionsNat_arrayOp (selection := selection)
    (intSelected := false) (intIds := intIds) (natSelected := natSelected) notArray membersNotArray
    (List.all_eq_true.mpr fun op _ => Option.isNone_iff_eq_none.mpr (unlinked op))
  have length : ∀ d ∈ members.map Input.declaration, ∀ function,
      input.contractModuleFunctionsNat members links selection false intIds natSelected d.name =
          some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length := fun d found _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees entry entryHeap d found
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  have declarationsNotExtern :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
    exact notExtern other otherMem
  have primitiveRuns := ready.countedNatArithPrimitivesRefineAtAnd links linked (isScalar.lift _)
    sliced natSliced notExtern (intIds := intIds) (entry := entry)
    (ghost := (MpzGhost.withMalloc entry entryHeap).headed)
    (runtime := contractArrayRuntimeOver base (MpzGhost.withMalloc entry entryHeap).headed)
    (projectionIds := projectionIds)
    (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _ found))
    (union.mono fun _ found => List.mem_append_right _ found)
    (Tactic.Certify.ArrayCall.ReadTie.natArithKeeps (StringsDefined input.program)).next
  refine ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound)
    (length declaration member function mapped) ?_
  cases tails
  · exact Tactic.Certify.ArrayCall.ReadTie.moduleCallRunOn
      (MpzGhost.withMalloc_framed entry entryHeap)
      (entry := entry) (ids := countedCallIdsAt marks)
      (pre := countedBigArgumentsAt (members.map Input.declaration) marks) rfl
      (callees entry entryHeap) lines
      (union.mono fun _ found => List.mem_append_left _ (List.mem_append_right _ found))
      externals.defines changes
      (fun _ closedCalls d found code value _ declarationFound =>
        CertiLean.Runtime.BigLet.of_immediateBigLets rfl rfl (bigLets d found code value)
          closedCalls declarationFound)
      (countedBigArgumentsAt_dropsPre (closedMarks_sound closed))
      (fun d found body bodyValue =>
        ContractLine.checkCountedWith_delFree (lines d found body bodyValue))
      primitiveRuns declarationsNotExtern unmapped member value mapped arguments state entryState
      result bodyState typed big bound execution
  · obtain ⟨namesNodup, parameterNamesNodup⟩ := nodups rfl
    have names : ((members.map Input.declaration).map (·.name)).Nodup := by
      rw [List.map_map]
      exact namesNodup
    exact Tactic.Certify.ArrayCall.ReadTie.moduleTailsCallRunOn
      (MpzGhost.withMalloc_framed entry entryHeap) (entry := entry) rfl
      (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
      (callees entry entryHeap)
      (fun _ found => by
        obtain ⟨member, memberFound, rfl⟩ := List.mem_map.mp found
        exact parameterNamesNodup member memberFound)
      lines
      (union.mono fun _ found => List.mem_append_left _ (List.mem_append_right _ found))
      externals.defines changes (countedBigArgumentsAt_dropsPre (closedMarks_sound closed))
      (fun _ closedCalls d found code value _ declarationFound =>
        CertiLean.Runtime.BigLet.of_immediateBigLets rfl rfl (bigLets d found code value)
          closedCalls declarationFound)
      primitiveRuns declarationsNotExtern unmapped member value mapped arguments state entryState
      result bodyState typed big bound execution

/-- **The members of a module with checked drops, contract calls, the Nat arithmetic and reads of the
`Array` table refine from big arguments**: `countedContractArrayModuleCallRefinesOverWith_linked` at
`tails = false`. It holds for every program. -/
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
      Tactic.Certify.ArrayCall.definesOps (fun op => !Tactic.Certify.ArrayCall.readOp op)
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
    {marks : Name → Option (List Nat)}
    (closed : closedMarks (members.map Input.declaration) marks = true)
    (bigLets :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        immediateBigLets (members.map Input.declaration)
          (countedDecIds code ++ countedCallIdsAt marks code) code = true)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleFunctionsNat members links selection false intIds natSelected
        declaration.name = some function) :
    CountedContractArrayModuleCallRefinesOver marks base input.program projectionIds
      (members.map Input.declaration) function declaration code :=
  ready.countedContractArrayModuleCallRefinesOverWith_linked links linked unlinked isScalar sliced
    natSliced externals changes notArray notExtern membersNotArray callees nofun lines closed bigLets
    member value mapped

end Closing.Input

end CertiLean.EndToEnd
