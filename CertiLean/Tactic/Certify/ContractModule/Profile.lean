/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Calls.OfBitVec

public import CertiLean.Contract.Counted.Module
public import CertiLean.Contract.DropsModule
public import CertiLean.Contract.DropsOnceModule
public import CertiLean.Contract.FieldsModule
public import CertiLean.Contract.Module
public import CertiLean.Contract.Rows.Int.ArithDropsModule
public import CertiLean.Contract.Rows.Int.ArithDropsTables
public import CertiLean.Contract.Rows.Int.ArithForward
public import CertiLean.Contract.Rows.Int.ArithMarkedTables
public import CertiLean.Contract.Rows.Int.ArithModule
public import CertiLean.Contract.Rows.Int.ArithOnceModule
public import CertiLean.Contract.Rows.Nat.AbsDropsTables
public import CertiLean.Contract.Rows.Nat.AbsNatArithTables
public import CertiLean.Contract.Rows.Nat.ArithCountedModule
public import CertiLean.Contract.Rows.Nat.ArithDropsHeader
public import CertiLean.Contract.Rows.Nat.ArithDropsModule
public import CertiLean.Contract.Rows.Nat.ArithDropsTables
public import CertiLean.Contract.Rows.Nat.ArithDropsTail
public import CertiLean.Contract.Rows.Nat.ArithFieldsModule
public import CertiLean.Contract.Rows.Nat.ArithFieldsTail
public import CertiLean.Contract.Rows.Nat.ArithModule
public import CertiLean.Contract.Rows.Nat.ArithOnceModule
public import CertiLean.Contract.Rows.Nat.CallDropsModule
public import CertiLean.Contract.Rows.Nat.IntArithTables
public import CertiLean.Contract.Rows.ObjectTagDrops
public import CertiLean.Contract.TablesModule
public import CertiLean.EndToEnd.Certify.ContractArrayModule
public import CertiLean.EndToEnd.Contract.TablesInitial
public import CertiLean.EndToEnd.Rows.NatAbsCall
public import CertiLean.EndToEnd.Rows.NatIntArithDropsModule
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.Calls.OfBitVec
public import CertiLean.Tactic.Certify.Contract.Nodes
public import CertiLean.Tactic.Certify.ContractModule.Candidate
public import CertiLean.Tactic.Certify.ContractModule.NatExternals
public import CertiLean.Tactic.Certify.Nat.ToIntCalls
public import CertiLean.Tactic.Certify.Once

/-!
# The claims, runtimes and profiles of the contract module route

The names of the claim and of its theorem for each choice of the route (`claimNames`), the runtime and the
profile of a member (`memberRuntimeProfile`), and the contract selection of the module (`selection`). It is
meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The selection of the contract route over the input `inputE` of the evaluation `evaluation`,
with the inline-closure header if `header`: the comparison, `ofNat` and `ofInt` nodes of the
lowered file (`Calls.contractNodes`, `Calls.ofNatNodes`, `Calls.ofIntNodes`), the selection
`Closing.ContractSelection` with no `ofBitVec` kind selected and its slices
(`Closing.ContractSelection.Slices`), and `lean_nat_to_int` not selected
(`Calls.natToIntSelection`): the nodes, the selection, its slices, and the selection of
`lean_nat_to_int` with its slice, selected at the node `natToInt?` when there is one. With the Nat
or `Int` arithmetic (`natArith`) or `lean_nat_to_int` the selection may have no comparison and no
conversion. -/
def selection (evaluation : Evaluation) (inputE programE namesNodupE : Expr)
    (header : Bool) (natArith : Bool := false) (natToInt? : Option Calls.NatToIntNode := none) :
    MetaM (List Calls.ContractNode × List Calls.OfNatNode ×
      List Calls.OfIntNode × Expr × Expr × Expr × Expr) := do
  let (intSelectedE, intSlicedE) ← Calls.natToIntSelection programE natToInt?
  let nodes ← Calls.contractNodes evaluation inputE header
  let ofNatNodes ← Calls.ofNatNodes evaluation inputE header
  let ofIntNodes ← Calls.ofIntNodes evaluation inputE header
  let (selectedE, idsE, slicesE) ← Calls.contractSelection nodes programE namesNodupE
    (ofNat := !ofNatNodes.isEmpty || !ofIntNodes.isEmpty || natArith || natToInt?.isSome)
  let (ofNatSelectedE, ofNatIdsE, ofNatSlicesE) ←
    Calls.ofNatSelection ofNatNodes programE namesNodupE
  let (ofIntSelectedE, ofIntIdsE, scalarToInt64E, ofIntSlicesE) ←
    Calls.ofIntSelection ofIntNodes programE namesNodupE
  let (ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE, ofBitVecSlicesE) ←
    Calls.noOfBitVecSelection programE
  let selectionE := mkAppN (mkConst ``Closing.ContractSelection.mk)
    #[selectedE, idsE, ofNatSelectedE, ofNatIdsE, ofIntSelectedE, ofIntIdsE, scalarToInt64E,
      ofBitVecSelectedE, ofBitVecIdsE, ofBitVecMkE, decIdsE]
  let slicedE := mkAppN (mkConst ``Closing.ContractSelection.Slices.mk)
    #[selectionE, programE, slicesE, ofNatSlicesE, ofIntSlicesE, ofBitVecSlicesE]
  return (nodes, ofNatNodes, ofIntNodes, selectionE, slicedE, intSelectedE, intSlicedE)

/-- The claim of the route and the theorem that states it: at the inline-closure header
(`header`), `EndToEnd.HeaderContractModuleCallRefines` and
`Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked` (at the arguments of
`headerRuntime`), and otherwise `EndToEnd.ContractModuleCallRefines` and
`Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`; with the Nat arithmetic of
`lean.h` (`natArith`), `EndToEnd.HeaderNatArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.natArithModuleCallRefinesOver_linked` (at the arguments of
`ContractHeader.claimBaseArgs`) at the header and `EndToEnd.NatArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.natArithModuleCallRefines_linked` otherwise, at once reads
(`once`) `EndToEnd.HeaderNatArithOnceModuleCallRefines` and
`Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked` at the header and
`EndToEnd.NatArithOnceModuleCallRefines` and
`Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefines_linked` otherwise; with the `Int`
arithmetic (`intArith`, at the LP64 header without count steps) `EndToEnd.IntArithModuleCallRefines`
and `Closing.Input.CalleeEntryReady.intArithModuleCallRefines_linked`, at once reads (`once`)
`EndToEnd.IntArithOnceModuleCallRefines` and
`Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefines_linked`; at once reads without the
arithmetic `EndToEnd.ContractOnceModuleCallRefines` at the LP64 header and
`EndToEnd.HeaderContractOnceModuleCallRefines` at the inline-closure header, both from
`Closing.Input.CalleeEntryReady.contractOnceModuleCallRefinesTied_linked` (at the arguments of
`baseArgs false` and of `headerRuntime`). With count steps
(`counted`): `EndToEnd.CountedContractModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedContractModuleCallRefines_linked`, at the header
`EndToEnd.HeaderCountedContractModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedContractModuleCallRefinesTied_linked` (at the arguments of
`headerRuntime`), and with the Nat arithmetic `EndToEnd.CountedNatArithModuleCallRefines` or
`EndToEnd.HeaderCountedNatArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked` (at the arguments of
`baseArgs`), at once reads `EndToEnd.CountedNatArithOnceModuleCallRefines` or
`EndToEnd.HeaderCountedNatArithOnceModuleCallRefines` and
`Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked`. With count steps and
drops (`drops`): `EndToEnd.CountedDropsModuleCallRefines` at the LP64 header and
`EndToEnd.HeaderCountedDropsModuleCallRefines` at the inline-closure header, both from
`Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked` (at the arguments of
`baseArgs false` and of `headerRuntime`), and with the Nat arithmetic
`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked` (with
`lean_nat_to_int` selected or not), with the calls of the table of the exported `Nat` runtime
functions (`natCalls`) `EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, with the Nat and
the `Int` arithmetic (`natArith && intArith`, at the LP64 header without tables)
`EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatIntArithModuleCallRefines_linked`, with them and the
calls of the table `EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatCallIntArithModuleCallRefines_linked`, with the `Int`
arithmetic (`intArith`, at the LP64 header)
`EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked`, at the header
`EndToEnd.HeaderCountedDropsNatArithModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked` (at the
arguments of `baseArgs`). With count steps, drops and the projected parameter fields of
`deepSetsModule` (`fields`): `EndToEnd.DeepSetsModuleCallRefines` at the LP64 header and
`EndToEnd.HeaderDeepSetsModuleCallRefines` at the inline-closure header, both from
`Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked` (at the arguments of the
drops claim), and with the Nat arithmetic `EndToEnd.DeepSetsNatArithModuleCallRefines` and
`EndToEnd.HeaderDeepSetsNatArithModuleCallRefines`, both from
`Closing.Input.CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked` (at the
arguments of `baseArgs`). With ground statics (`tables`, at the LP64 header without count steps,
drops and the arithmetic of `lean.h`): `EndToEnd.ContractTablesModuleCallRefines` and
`Closing.Input.CalleeEntryReady.contractTablesModuleCallRefines_linked`, with drops
`EndToEnd.CountedDropsTablesModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefines_linked`, with drops and the
Nat arithmetic `EndToEnd.CountedDropsNatArithTablesModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked`, with drops and
the `Int` arithmetic (`intArith`) `EndToEnd.CountedDropsIntArithTablesModuleCallRefines`, at the
inline-closure header `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`, both from
`Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`, at a marking of
the call positions (`marked`) `EndToEnd.CountedMarkedIntArithTablesModuleCallRefines` and
`EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines`, both from
`Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`, at a marking
without the `Int` arithmetic `EndToEnd.CountedMarkedTablesModuleCallRefines` from
`Closing.Input.CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked`, with drops and
the calls of `Int.natAbs` (`natAbs`) `EndToEnd.CountedDropsNatAbsTablesModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked`, with both
`EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatArithNatAbsTablesModuleCallRefines_linked`, with drops
and the Nat and the `Int` arithmetic `EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines` and
`Closing.Input.CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked`. At the
reads of the `Array` table (`array`, with drops): `EndToEnd.CountedContractArrayModuleCallRefines`,
at the inline-closure header `EndToEnd.HeaderCountedContractArrayModuleCallRefines`, both from
`Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked` (at the
arguments of `baseArgs false` and of `headerRuntime`). -/
def claimNames (header : Bool) (natArith : Bool := false) (counted : Bool := false)
    (intArith : Bool := false) (drops : Bool := false) (once : Bool := false)
    (tables : Bool := false) (fields : Bool := false) (natCalls : Bool := false)
    (array : Bool := false) (natAbs : Bool := false) (marked : Bool := false) : Name × Name :=
  if array then
    (if header then ``EndToEnd.HeaderCountedContractArrayModuleCallRefines
      else ``EndToEnd.CountedContractArrayModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked)
  else if tables && drops && natAbs && natArith then
    (``EndToEnd.CountedDropsNatArithNatAbsTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatArithNatAbsTablesModuleCallRefines_linked)
  else if tables && drops && natAbs && marked then
    (``EndToEnd.CountedMarkedNatAbsTables, ``Closing.Input.CalleeEntryReady.countedMarkedNatAbsTables)
  else if tables && drops && natAbs then
    (``EndToEnd.CountedDropsNatAbsTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatAbsTablesModuleCallRefines_linked)
  else if tables && drops && natArith && intArith then
    (``EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatIntArithTablesModuleCallRefines_linked)
  else if tables && drops && natArith then
    (``EndToEnd.CountedDropsNatArithTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked)
  else if tables && drops && intArith && marked then
    (if header then ``EndToEnd.HeaderCountedMarkedIntArithTablesModuleCallRefines
      else ``EndToEnd.CountedMarkedIntArithTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked)
  else if tables && drops && intArith then
    (if header then ``EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines
      else ``EndToEnd.CountedDropsIntArithTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked)
  else if tables && drops && marked then
    (``EndToEnd.CountedMarkedTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedMarkedTablesModuleCallRefines_linked)
  else if tables && drops then
    (``EndToEnd.CountedDropsTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefines_linked)
  else if tables then
    (``EndToEnd.ContractTablesModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.contractTablesModuleCallRefines_linked)
  else if fields && natArith then
    (if header then ``EndToEnd.HeaderDeepSetsNatArithModuleCallRefines
      else ``EndToEnd.DeepSetsNatArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.deepSetsNatArithModuleCallRefinesOver_linked)
  else if drops && natArith && intArith && natCalls && !header then
    (``EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatCallIntArithModuleCallRefines_linked)
  else if drops && natArith && intArith && !header then
    (``EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatIntArithModuleCallRefines_linked)
  else if drops && natArith && natCalls && !header then
    (``EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked)
  else if drops && natArith && header then
    (``EndToEnd.HeaderCountedDropsNatArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked)
  else if drops && natArith then
    (``EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked)
  else if drops && intArith && !header && !fields then
    (``EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked)
  else if fields then
    (if header then ``EndToEnd.HeaderDeepSetsModuleCallRefines
      else ``EndToEnd.DeepSetsModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked)
  else if drops then
    (if header then ``EndToEnd.HeaderCountedDropsModuleCallRefines
      else ``EndToEnd.CountedDropsModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked)
  else if intArith && once then
    (``EndToEnd.IntArithOnceModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefines_linked)
  else if counted && natArith && once then
    (if header then ``EndToEnd.HeaderCountedNatArithOnceModuleCallRefines
      else ``EndToEnd.CountedNatArithOnceModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked)
  else if natArith && once then
    if header then
      (``EndToEnd.HeaderNatArithOnceModuleCallRefines,
        ``Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked)
    else
      (``EndToEnd.NatArithOnceModuleCallRefines,
        ``Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefines_linked)
  else if once then
    (if header then ``EndToEnd.HeaderContractOnceModuleCallRefines
      else ``EndToEnd.ContractOnceModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.contractOnceModuleCallRefinesTied_linked)
  else if intArith then
    (``EndToEnd.IntArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.intArithModuleCallRefines_linked)
  else if counted && natArith then
    (if header then ``EndToEnd.HeaderCountedNatArithModuleCallRefines
      else ``EndToEnd.CountedNatArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked)
  else if counted && header then
    (``EndToEnd.HeaderCountedContractModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedContractModuleCallRefinesTied_linked)
  else if counted then
    (``EndToEnd.CountedContractModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.countedContractModuleCallRefines_linked)
  else if header && natArith then
    (``EndToEnd.HeaderNatArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.natArithModuleCallRefinesOver_linked)
  else if natArith then
    (``EndToEnd.NatArithModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.natArithModuleCallRefines_linked)
  else if header then
    (``EndToEnd.HeaderContractModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked)
  else
    (``EndToEnd.ContractModuleCallRefines,
      ``Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked)

/-- The runtime, the projection identifiers and the proof of the `lean_is_scalar` layer at which
`Closing.Input.CalleeEntryReady.contractModuleCallRefinesTied_linked` states
`EndToEnd.HeaderContractModuleCallRefines` over the program `programE`: the arguments of
`ContractModuleCallRefinesTied` in the definition of the claim, the data runtime layers over
`dispatcherBase` at the generated-main projection identifiers, whose `lean_is_scalar` layer is
`DataRuntimeIncludes.dataRuntime`. -/
def headerRuntime (programE : Expr) : MetaM (Array Expr) := do
  let info ← getConstInfo ``EndToEnd.HeaderContractModuleCallRefines
  let body ← lambdaTelescope info.value! fun parameters body => do
    let some programParameter := parameters[0]? | throwError "unexpected claim {info.value!}"
    return body.replaceFVar programParameter programE
  let arguments := body.getAppArgs
  let some runtimeE := arguments[1]? | throwError "unexpected claim {body}"
  let some idsE := arguments[2]? | throwError "unexpected claim {body}"
  let includesE := mkAppN (mkConst ``DataRuntimeIncludes.dataRuntime) runtimeE.getAppArgs
  let isScalarE := mkApp4 (mkConst ``DataRuntimeIncludes.isScalar) runtimeE programE idsE includesE
  return #[runtimeE, idsE, isScalarE]

/-- The base runtime, the projection identifiers and the proof of the `lean_is_scalar` layer at
which `Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked` states the
claim of `claimNames header true true` over the program `programE`: those of
`ContractHeader.claimBaseArgs` at the inline-closure header (`header`), and otherwise
`dispatcher`, `dispatcherIds` and the `lean_is_scalar` layer of `dataRuntimeIncludes_dispatcher`. -/
def baseArgs (header : Bool) (programE : Expr) : MetaM (Array Expr) := do
  if header then return ← ContractHeader.claimBaseArgs true true programE
  return #[mkApp (mkConst ``EndToEnd.dispatcher) programE, mkConst ``EndToEnd.dispatcherIds,
    ← mkAppM ``DataRuntimeIncludes.isScalar
      #[mkApp (mkConst ``EndToEnd.dataRuntimeIncludes_dispatcher) programE]]

/-- The runtime and the profile of a member over the program `programE` of the input `inputE` at
the headed ghost `ghostE` of `MpzGhost.withMalloc`, with drops and the `Int` arithmetic at the
inline-closure header, those of `EndToEnd.HeaderCountedDropsIntArithTablesModuleCallRefines`: the
runtime `ContractLayer.extend (IntArithRun.extend data ghost) ghost` over the data runtime layers
`data` of `headerRuntime`, and the profile `BodyProfile.headerDropsOver input rfl globalsE` at the
data layers of `DataRuntimeIncludes.dataRuntime` lifted through both added layers
(`DataRuntimeIncludes.lift`, their added calls found by unification). -/
def headerIntArithProfile (inputE programE globalsE ghostE : Expr) : MetaM (Expr × Expr) := do
  let header ← headerRuntime programE
  let some dataE := header[0]? | throwError "unexpected header runtime"
  let some idsE := header[1]? | throwError "unexpected header runtime"
  let baseE ← mkAppM ``CertiLean.Tactic.Header.IntArithRun.extend #[dataE, ghostE]
  let runtimeE ← mkAppM ``ContractLayer.extend #[baseE, ghostE]
  let lift (includes : Expr) : MetaM Expr := do
    let partialE := mkAppN (mkConst ``DataRuntimeIncludes.lift)
      ((← instantiateMVars (← inferType includes)).getAppArgs.push includes)
    return mkApp partialE (← mkFreshExprMVar (← whnf (← inferType partialE)).bindingDomain!)
  let liftedE ← lift (← lift (mkAppN (mkConst ``DataRuntimeIncludes.dataRuntime) dataE.getAppArgs))
  unless ← isDefEq (← inferType liftedE)
      (mkApp3 (mkConst ``DataRuntimeIncludes) runtimeE programE idsE) do
    throwError "unexpected data layers of the header runtime {runtimeE}"
  let liftedE ← instantiateMVars liftedE
  if liftedE.hasExprMVar then
    throwError "unexpected data layers of the header runtime {runtimeE}"
  let inline := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return (runtimeE, mkAppN (mkConst ``BodyProfile.headerDropsOver)
    #[inputE, inline, globalsE, runtimeE, liftedE])

/-- The runtime and the profile of a member over the program `programE` at the entry world
`entry` and the entry heap `entryHeap`: with drops (`drops`, at the LP64 header) the runtime
`ContractLayer.extend (EndToEnd.dispatcher programE) ghost` and the profile
`BodyProfile.contractWith programE globalsE ghost` (`Module.profileAtInput`) at the headed ghost
`ghost = (MpzGhost.withWord entry entryHeap).headed`, the ghost of
`EndToEnd.CountedDropsModuleCallRefines`, and with the Nat arithmetic (`natArith`) the runtime
`ContractLayer.extend (NatArithRun.extend (EndToEnd.dispatcher programE) ghost) ghost` and the
profile `BodyProfile.natArithAt programE globalsE ghost` at
`ghost = (MpzGhost.withMalloc entry entryHeap).headed`, the ghost of
`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines`, at the inline-closure header
(`header`) with `NatArithRun.extend` over the data runtime layers of `dispatcherBase` at the
generated-main projection identifiers (read off `EndToEnd.headerNatArith_isScalar`) and the profile
`BodyProfile.headerNatArithDrops input rfl globalsE ghost`, those of
`EndToEnd.HeaderCountedDropsNatArithModuleCallRefines`, and at the header without the Nat
arithmetic the runtime `ContractLayer.extend data ghost` over the data runtime layers `data` of
`headerRuntime` and the profile `BodyProfile.headerDrops input rfl globalsE ghost` at the headed
ghost of `MpzGhost.withWord`, those of `EndToEnd.HeaderCountedDropsModuleCallRefines`, and at
the header with the `Int` arithmetic (`intArith`) those of `headerIntArithProfile`;
`ContractHeader.runtimeProfileOf` otherwise. With the calls of the table of the exported `Nat`
runtime functions (`natCalls`, with drops and the Nat arithmetic at the LP64 header) the runtime
`ContractLayer.extend (NatExternal.extend (EndToEnd.dispatcher programE) ghost) ghost` and the
profile `BodyProfile.natCallAt programE globalsE ghost nodup` at the distinct definition names
`nodup` of the certificate of the input, those of
`EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines`, and with the `Int` arithmetic
(`intArith`) the runtime `ContractLayer.extend (NatExternal.extend (IntArithRun.extend
(EndToEnd.dispatcher programE) ghost) ghost) ghost` and the profile
`BodyProfile.natCallIntArithAt programE globalsE ghost nodup`, those of
`EndToEnd.Closing.Input.CountedDropsNatCallIntArithModuleCallRefines`. With the `Int` arithmetic of
`lean.h` (`intArith`, with drops at the LP64 header) the runtime
`ContractLayer.extend (IntArithRun.extend (EndToEnd.dispatcher programE) ghost) ghost` and the
profile `BodyProfile.intArithAt programE globalsE ghost` at
`ghost = (MpzGhost.withMalloc entry entryHeap).headed`, those of
`EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines`. With both
(`natArith && intArith`, at the LP64 header) the runtime `ContractLayer.extend (NatArithRun.extend
(IntArithRun.extend (EndToEnd.dispatcher programE) ghost) ghost) ghost` and the profile
`BodyProfile.natIntArithAt programE globalsE ghost` at the same ghost, those of
`EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines` and of
`EndToEnd.Closing.Input.CountedDropsNatIntArithModuleCallRefines`. At the reads of
the `Array` table (`arrayNodup?`, the proof that the definition names of the program are
distinct) the runtime `EndToEnd.contractArrayRuntime programE ghost` and the profile
`BodyProfile.contractArray programE globalsE ghost nodup` at the headed ghost
`ghost = (MpzGhost.withMalloc entry entryHeap).headed`, those of
`EndToEnd.CountedContractArrayModuleCallRefines`, and at the inline-closure header the runtime
`EndToEnd.headerContractArrayRuntime programE ghost` and the profile
`BodyProfile.headerArrayDrops input rfl globalsE ghost nodup`, those of
`EndToEnd.HeaderCountedContractArrayModuleCallRefines`. -/
def memberRuntimeProfile (drops header : Bool) (inputE programE globalsE entry entryHeap : Expr)
    (natArith intArith : Bool) (natCalls : Bool := false) (arrayNodup? : Option Expr := none)
    (natAbs : Bool := false) :
    MetaM (Expr × Expr) := do
  if let some nodupE := arrayNodup? then
    let ghostE := mkApp (mkConst ``MpzGhost.headed)
      (mkApp2 (mkConst ``MpzGhost.withMalloc) entry entryHeap)
    if header then
      let inline := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      return (mkApp2 (mkConst ``EndToEnd.headerContractArrayRuntime) programE ghostE,
        mkAppN (mkConst ``BodyProfile.headerArrayDrops)
          #[inputE, inline, globalsE, ghostE, nodupE])
    return (mkApp2 (mkConst ``EndToEnd.contractArrayRuntime) programE ghostE,
      ← Module.profileAtInput inputE (mkAppN (mkConst ``BodyProfile.contractArray)
        #[programE, globalsE, ghostE, nodupE]))
  unless drops do
    return ← ContractHeader.runtimeProfileOf header inputE programE globalsE entry entryHeap
      natArith intArith
  let ghostE := mkApp (mkConst ``MpzGhost.headed) (mkApp2
    (mkConst (if natArith || intArith || (natAbs && !header) then ``MpzGhost.withMalloc
      else ``MpzGhost.withWord)) entry entryHeap)
  if header then
    let inline := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    if intArith then
      return ← headerIntArithProfile inputE programE globalsE ghostE
    unless natArith do
      let some dataE := (← headerRuntime programE)[0]? | throwError "unexpected header runtime"
      return (← mkAppM ``ContractLayer.extend #[dataE, ghostE],
        mkApp4 (mkConst ``BodyProfile.headerDrops) inputE inline globalsE ghostE)
    let dataE := (← inferType (mkApp (mkConst ``EndToEnd.headerNatArith_isScalar) programE)).appArg!
    let baseE ← mkAppM ``CertiLean.Tactic.Header.NatArithRun.extend #[dataE, ghostE]
    return (← mkAppM ``ContractLayer.extend #[baseE, ghostE],
      mkApp4 (mkConst ``BodyProfile.headerNatArithDrops) inputE inline globalsE ghostE)
  let dispatcherE := mkApp (mkConst ``EndToEnd.dispatcher) programE
  let natAbsE ← mkAppM ``CertiLean.Tactic.Header.NatAbs.extend
    #[← mkAppM ``CertiLean.Tactic.Header.IntArithRun.extend #[dispatcherE, ghostE], ghostE]
  let baseE ← if natAbs && natCalls then
      mkAppM ``Closing.Input.natAbsCallBase #[programE, ghostE]
    else if natAbs && natArith then
      mkAppM ``CertiLean.Tactic.Header.NatArithRun.extend #[natAbsE, ghostE]
    else if natAbs then pure natAbsE
    else if natCalls && intArith then
      mkAppM ``CertiLean.Tactic.Header.NatExternal.extend
        #[← mkAppM ``CertiLean.Tactic.Header.IntArithRun.extend #[dispatcherE, ghostE], ghostE]
    else if natCalls then
      mkAppM ``CertiLean.Tactic.Header.NatExternal.extend #[dispatcherE, ghostE]
    else if natArith && intArith then
      mkAppM ``CertiLean.Tactic.Header.NatArithRun.extend
        #[← mkAppM ``CertiLean.Tactic.Header.IntArithRun.extend #[dispatcherE, ghostE], ghostE]
    else if natArith then
      mkAppM ``CertiLean.Tactic.Header.NatArithRun.extend #[dispatcherE, ghostE]
    else if intArith then
      mkAppM ``CertiLean.Tactic.Header.IntArithRun.extend #[dispatcherE, ghostE]
    else pure dispatcherE
  let runtimeE ← mkAppM ``ContractLayer.extend #[baseE, ghostE]
  let profileE ← if natCalls then
      pure (mkApp4 (mkConst (if natAbs then ``BodyProfile.natAbsCallAt
          else if intArith then ``BodyProfile.natCallIntArithAt
          else ``BodyProfile.natCallAt)) programE globalsE ghostE
        (← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
          #[none, none, none, none, none, none, none, none,
            mkApp (mkConst ``Closing.Input.programCertificate) inputE]))
    else pure (mkApp3
      (mkConst (if natAbs && natArith then ``BodyProfile.natArithNatAbsAt
        else if natAbs then ``BodyProfile.natAbsAt
        else if natArith && intArith then ``BodyProfile.natIntArithAt
        else if natArith then ``BodyProfile.natArithAt
        else if intArith then ``BodyProfile.intArithAt else ``BodyProfile.contractWith))
      programE globalsE ghostE)
  return (runtimeE, ← Module.profileAtInput inputE profileE)

/-- The existing member profile with an explicitly checked object-tag target in the counted
header-drops mode. Every other mode retains `memberRuntimeProfile`. -/
def memberRuntimeProfileWithObjectTags (drops header : Bool)
    (inputE programE globalsE entry entryHeap : Expr)
    (natArith intArith : Bool) (natCalls : Bool := false) (arrayNodup? : Option Expr := none)
    (natAbs : Bool := false) (objectTags : Bool := false) : MetaM (Expr × Expr) := do
  unless objectTags do
    return ← memberRuntimeProfile drops header inputE programE globalsE entry entryHeap
      natArith intArith natCalls arrayNodup? natAbs
  unless drops && header && !natArith && !intArith && !natCalls &&
      arrayNodup?.isNone && !natAbs do
    throwError "object-tag target requires the counted header-drops profile"
  let ghostE := mkApp (mkConst ``MpzGhost.headed)
    (mkApp2 (mkConst ``MpzGhost.withWord) entry entryHeap)
  let inline := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let some dataE := (← headerRuntime programE)[0]? | throwError "unexpected header runtime"
  let names ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let profile := mkAppN (mkConst ``BodyProfile.headerObjectTagDrops)
    #[inputE, inline, globalsE, ghostE, names]
  let .forallE _ wrapper _ _ ← inferType profile
    | throwError "unexpected checked object-tag profile"
  let some (_, lhs, rhs) := wrapper.eq?
    | throwError "unexpected object-tag wrapper equality"
  let wrapperProof ← Body.kernelProveEq lhs rhs
  return (← mkAppM ``ContractLayer.extend #[dataE, ghostE], mkApp profile wrapperProof)

/-- The type of the next premise of the statement `type` after the arguments `arguments`. -/
def binderAt (type : Expr) (arguments : Array Expr) : MetaM Expr := do
  let .forallE _ binder _ _ ← Meta.instantiateForall type arguments
    | throwError "unexpected statement {type}"
  return binder

/-- First use of each once cell in member order. The indices in the witness refer to this
order. With a separate cell budget, stop at the first excess cell and refuse the
whole table, since a partial table could miss reads on one arm of a branch. -/
private def bodyReads (evaluation : Evaluation) (members : List Nat)
    (budget : Option Nat := none) : List Once.Read := Id.run do
  let mut seen : NameSet := {}
  let mut reverse := []
  for index in members do
    let some definition := evaluation.definitions[index]? | continue
    let .code code := definition.declaration.value | continue
    for read in Once.codeReads evaluation.functions code do
      if seen.contains read.name then continue
      if let some limit := budget then
        if seen.size ≥ limit then return []
      seen := seen.insert read.name
      reverse := read :: reverse
  return reverse.reverse

/-- First read of each closed term in member order for the same recording sizes as
`Once.onceReadsWithin`. -/
def moduleReads (recording : Recording) (evaluation : Evaluation) (members : List Nat) :
    List Once.Read :=
  if recording.declarationNames.size ≤ Once.maxLinkedDeclarations then
    bodyReads evaluation members
  else []

/-- Bound the C function definitions and the full recording. Simple ground values
have no function to check (`Direct.emitFunctionDefinition`), so unused space in the
body budget can hold more static data. Use the evaluation's count to avoid rebuilding
the emitter's tables for every initializer. -/
def initializerTablesFit (recording : @& Recording) (evaluation : @& Evaluation)
    (limit : Nat := Once.maxLinkedDeclarations) : Bool :=
  let size := recording.declarationNames.size
  let bodies := evaluation.definitions.length
  size == recording.localDeclarations.size && bodies ≤ size && bodies ≤ limit && size ≤ 2 * limit

/-- Once cells for the counted route. For larger recordings, check each group of members and
all its distinct reads against one budget. A full recording must also fit the body and
declaration limits. In a cut recording, only the readers need a witness. All kernel
checks use the entire recording. -/
def countedReads (recording : Recording) (evaluation : Evaluation) (members : List Nat) :
    List Once.Read :=
  if recording.declarationNames.size ≤ Once.maxLinkedDeclarations then
    moduleReads recording evaluation members
  else if members.length < Once.maxLinkedDeclarations &&
      (initializerTablesFit recording evaluation || recording.isCut) then
    bodyReads evaluation members (some (Once.maxLinkedDeclarations - members.length))
  else []

/-- The text of the holes that the witness `witness` leaves in the body of the definition `name`
of the evaluation `evaluation` (`BodyWitness.holes`): the head node of each (`codeText`) and,
when a hole is a `cases`, why the search with node checks leaves it there: the body validator
takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), while a `cases` on an
object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`),
which the route does not run. Empty when the evaluation has no body of that name. -/
def memberHolesText (evaluation : Evaluation) (name : Name) (witness : BodyWitness) : String :=
  match evaluation.definitions.find? (·.declaration.name == name) with
  | some definition => match definition.declaration.value with
    | .code code =>
        let names := definition.declaration.params.toList.map fun parameter =>
          (parameter.fvarId, parameter.binderName)
        let holes := witness.holes code
        let cases := holes.any fun | .cases _ => true | _ => false
        let why := if cases then "; the body validator takes a `cases` only on a discriminant of \
            the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator \
            of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not \
            run"
          else ""
        s!": {"; ".intercalate (holes.map (codeText names))}{why}"
    | .extern _ => ""
  | none => ""

end CertiLean.Tactic.Certify.ContractModule
