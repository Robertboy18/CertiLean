/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Simulation.Contract.CountedLine
public meta import CertiLean.Simulation.Contract.RouteLine
public meta import CertiLean.Tactic.Certify.ReadDrops

public import CertiLean.Contract.Header
public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.Simulation.Concrete.Body.RunValidate
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.ReadDrops

/-!
# The array route at the inline-closure header

The array route (`Closing.Input.CalleeEntryReady.arrayCallRefines`) runs at the runtime of the
closed theorems extended by the contracts of the `Array` table, whose profile `BodyProfile.array`
has no fact of the generated-main projection helpers: a body that projects an object field
(`proj[i]`) before it calls an operation of the table, as a structure accessor that reads the
size of an array field does, is not certified there. For an input evaluated with the
inline-closure header (`input.inlineClosure = true`), whose program defines the transparent helpers
of the generated-main inline header, the route runs at the data runtime layers over
`EndToEnd.dispatcherBase` at the generated-main projection identifiers instead, the base runtime of
`EndToEnd.headerContractRuntime`:

* `EndToEnd.headerArrayRuntime`: those layers extended by the calls of the contracts of
  `arrayEntries` at a ghost (`ContractLayer.Call`);
* `BodyProfile.headerArray`: `BodyProfile.headerContractOver` at that runtime, with the projection
  facts of `BodyProfile.header`, and the callees of the table at the definitions of the program
  (`ArrayCallees.ofNodup`), under which the body validator certifies the `arrayCall` lines;
* `EndToEnd.HeaderArrayCallRefines`, `EndToEnd.HeaderCountedArrayCallRefines`:
  `ArrayCallRefinesAt` and `CountedArrayCallRefinesAt` at that runtime at every ghost, at those
  identifiers, the claims of the route, which `CalleeEntryReady.arrayCallRunAt` and
  `CalleeEntryReady.countedArrayCallRunAt` prove at every ghost: they hold at every runtime that
  includes the contracts of the table (`ContractLayer.includesOf_union`) and at every projection
  naming;
* `EndToEnd.HeaderArrayModuleCallRefines`, `EndToEnd.HeaderCountedArrayModuleCallRefines`:
  `ArrayModuleCallRefinesAt` and `CountedArrayModuleCallRefinesAt` at that runtime at every ghost,
  the claims of the array module route at that header (`Tactic.Certify.ArrayModule.certify`), for
  a module of a wrapper and its `_redArg` one of whose bodies projects before an `Array` call;
* `Tactic.Certify.ArrayHeader.candidate`: whether `certilean` evaluates a body under
  `Config.lp64InlineClosure` for this route: it passes `ContractLine.check []` or
  `ContractLine.checkCounted []`, projects or unboxes an object (`Module.projects`) and calls an
  operation of the table (`callsArray`).

## Scope

The definitions are stated for every program and every input evaluated with the inline-closure
header, not one example. The array route of the certify verdict at that header concludes
`HeaderArrayCallRefines` or `HeaderCountedArrayCallRefines` by `CalleeEntryReady.arrayCallRunAt` or
`CalleeEntryReady.countedArrayCallRunAt` at every ghost, at a body certified under
`BodyProfile.headerArray` at every ghost, with `ArrayCallees.Externals` by kernel reduction.
-/

@[expose] public meta section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Certify.ArrayCall (arrayEntries)

/-- The data runtime layers over `dispatcherBase` at the generated-main projection identifiers,
over `program`, extended by the calls of the contracts of `arrayEntries` at the ghost `ghost`
(`ContractLayer.Call`). -/
abbrev headerArrayRuntime (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    (ContractLayer.Call arrayEntries ghost
      (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection))

/-- `ArrayCallRefinesAt` at `headerArrayRuntime program ghost` for every ghost, at the
generated-main projection identifiers: every terminating run of `code` at the source model with the
`Array` calls is a
`ClightCallRunAt (GatedRouteTie (StringsDefined program) (ThunksDefined program))` of
`function`. -/
def HeaderArrayCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    ArrayCallRefinesAt program (headerArrayRuntime program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection function declaration code

/-- `CountedArrayCallRefinesAt` at `headerArrayRuntime program ghost` for every ghost, at the
generated-main projection identifiers: the same runs under the tie of the array route and the
counts (`GatedCountedTie True (StringsDefined program) (ThunksDefined program)`). -/
def HeaderCountedArrayCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    CountedArrayCallRefinesAt program (headerArrayRuntime program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection function declaration code

/-- `ArrayModuleCallRefinesAt` at `headerArrayRuntime program ghost` for every ghost, at the
generated-main projection identifiers: the claim of a declaration of a module `P`, whose calls of
the declarations of `P` run their bodies. -/
def HeaderArrayModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    ArrayModuleCallRefinesAt program (headerArrayRuntime program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

/-- `CountedArrayModuleCallRefinesAt` at `headerArrayRuntime program ghost` for every ghost, at the
generated-main projection identifiers: the claim of a declaration of a module `P` under the tie
of the array route and the counts. -/
def HeaderCountedArrayModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ ghost : MpzGhost,
    CountedArrayModuleCallRefinesAt program (headerArrayRuntime program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- The profile of the array route at the inline-closure header, for an input evaluated with that
header (`inline`): `BodyProfile.headerContractOver` at `EndToEnd.headerArrayRuntime input.program
ghost`, whose data layers are those of `DataRuntimeIncludes.dataRuntime` lifted to the calls of the
contracts of the table (`DataRuntimeIncludes.lift`), with the callees of the `Array` table of the
program (`ArrayCallees.ofNodup`), so that its `arrayCall` node checks the calls of the table.
The external decrement header also permits owned releases after projections. -/
noncomputable def BodyProfile.headerArray (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program (EndToEnd.headerArrayRuntime input.program ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerContractOver input inline globals
      ((DataRuntimeIncludes.dataRuntime _ _ _).lift _) with
    decrementHeader := some ⟨EndToEnd.inlineDecrementHeader (input.inlineHeader_build_eq inline)⟩
    arrayCallees := some (ArrayCallees.ofNodup input.program definitionNamesNodup) }

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify.ArrayHeader

open Lean
open Lean.Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether a body calls an operation of the `Array` table (`Source.Model.ArrayOp.ofName?`) in a
`let` of its spine (through count steps and scalar setters) or of an arm of one of its `cases`
blocks. -/
partial def callsArray : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .fap name _ => (Source.Model.ArrayOp.ofName? name).isSome
        | _ => false) || callsArray next
  | .cases cases => cases.alts.any fun alternative => callsArray alternative.getCode
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .sset _ _ _ _ _ next _ | .uset _ _ _ next _ =>
      callsArray next
  | _ => false

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the array route at the inline-closure header: it passes `ContractLine.check []` or
`ContractLine.checkCounted []` or the owned release check, projects or unboxes an object (`Module.projects`), whose facts
`BodyProfile.array` lacks, and calls an operation of the `Array` table (`callsArray`). -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) : Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.find? (·.declaration.name == f) with
    | some definition =>
      match definition.declaration.value with
      | .code code =>
        (ContractLine.check [] [definition.declaration] code ||
            ContractLine.checkCounted [] [definition.declaration] code ||
            readDropModuleCheckWith true true [definition.declaration] (code.size + 1)) &&
          Module.projects code && callsArray code
      | _ => false
    | none => false
  | _ => false

/-- The claim of the array route: `ArrayCallRefines`, at the inline-closure header (`header`)
`HeaderArrayCallRefines`, and their counted forms when `counted`. -/
def claimName (counted header : Bool) : Name :=
  match counted, header with
  | false, false => ``ArrayCallRefines
  | false, true => ``HeaderArrayCallRefines
  | true, false => ``CountedArrayCallRefines
  | true, true => ``HeaderCountedArrayCallRefines

/-- The proof of the claim of the array route at the inline-closure header, of
`HeaderArrayCallRefines` (`HeaderCountedArrayCallRefines` when `counted`): at every ghost,
`CalleeEntryReady.arrayCallRunAt` (`countedArrayCallRunAt`) at `headerArrayRuntime`, which
includes the contracts of the table (`ContractLayer.includesOf_union` over the data runtime
layers), and the generated-main projection identifiers, on the premises `entryReadyE` and
`calleeBodyE` of the input `inputE`, the externals `externalsE` of the program `programE` at the
names `namesNodupE` (`ArrayCallees.Externals.defines`), `notArrayE`, the body certified at every
ghost `bodyReadyE`, the excluded names `excludedE`, the line check `lineE` and, unless `counted`,
`notOwnedE`. -/
def claimProof (inputE entryReadyE calleeBodyE programE namesNodupE externalsE notArrayE bodyReadyE
    excludedE lineE notOwnedE : Expr) (counted : Bool) : MetaM Expr :=
  withLocalDeclD `ghost (mkConst ``MpzGhost) fun ghost => do
    let idsE ← mkProjection
      (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers) `projection
    let baseE := mkApp3 (mkConst ``DataRuntime) (mkConst ``dispatcherBase) programE idsE
    let includesE := mkApp3 (mkConst ``ContractLayer.includesOf_union)
      (mkConst ``Tactic.Certify.ArrayCall.arrayEntries) baseE ghost
    let definesE := mkApp3 (mkConst ``ArrayCallees.Externals.defines) programE namesNodupE externalsE
    mkLambdaFVars #[ghost] (mkAppN (mkConst (if counted then
        ``Closing.Input.CalleeEntryReady.countedArrayCallRunAt
      else ``Closing.Input.CalleeEntryReady.arrayCallRunAt))
      (#[inputE, mkConst ``ObjectReading.strict, entryReadyE, calleeBodyE,
        mkApp2 (mkConst ``headerArrayRuntime) programE ghost,
        idsE, ghost, includesE, definesE, notArrayE, mkApp bodyReadyE ghost, excludedE, lineE] ++
        if counted then #[] else #[notOwnedE]))

end CertiLean.Tactic.Certify.ArrayHeader
