/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.ContractModule.Builder
public import CertiLean.Tactic.Certify.DropsInitialClaim
public import CertiLean.Tactic.Certify.OwnedBigClaim

/-!
# The contract route of `certilean` for a module with members

A body of the line route that calls other functions of its C file, where some body of the module
calls a comparison of the contract registry, is not on the module route (`Tactic.Certify.Module`):
the search over `BodyProfile.dispatcher` leaves a hole at each comparison. It is not on the
single-declaration contract route either: that route closes the calls of `[declaration]` alone, so
a call of another function of the C file is a hole there. Nor is a body that calls itself (and no
other function of the C file): the single-declaration route's `ContractLine.check` rejects a full
application of the declaration, so this route takes it as the module of its definition alone
(`Module.callsItself`), with a call target for its own declaration. So it takes a body of a single
declaration that decrements an object (a `dec` of a `Nat` temporary after the Nat arithmetic of
`lean.h`, as in `Fin.add`) when no route before it does (`alone`), with drops.

This route takes such a body (`candidate`): every body of the module passes
`ContractLine.check [] []`, and one of them calls a comparison of the registry or the Nat arithmetic
of `lean.h` (`ContractHeader.callsContract`) or, in a module of more than one declaration,
`Int.ofNat`; at the pass `Verdict.Last.registry` (`registry`) also an `ofNat` or `ofInt`
conversion of the registry (`Contract.callsRegistry`) when the call route at the dispatcher may not
take the body. Its members are those of the module route (`Module.members?`), with their inputs and
readiness theorems for the line route (`Module.addMembers`), evaluated with the inline-closure
header when a body of the module projects or unboxes an object (`Module.projects`), as on the
single-declaration contract route. Each member's body is certified at every entry world and entry
heap by one kernel evaluation of `BodyModule.validate` under the contract profile
(`ContractHeader.runtimeProfileOf`, at the header of the input's certificate), over the function map
`Closing.Input.contractModuleFunctions` and a call table with one target per member, then the header
targets and the comparison, `ofNat` and `ofInt` targets of the single-declaration route
(`BodyModule.validate_sound`). `f.certified.refines` states `ContractModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`, or at the header
`HeaderContractModuleCallRefines`, from `contractModuleCallRefinesTied_linked` at the data runtime
layers over `dispatcherBase` at the generated-main projection identifiers (`headerRuntime`). When a
body of the module calls `Int.ofNat`, the lowered `lean_nat_to_int` is a call target
(`Calls.natToIntNode?`, selected in the function map); with count steps only a module with drops at
the LP64 header takes it, at the claim with the Nat arithmetic (whose selection of kinds may be
empty), from `Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked`, or when
a body calls the `Int` arithmetic below, at the claim with the `Int` arithmetic. A module with drops
at the LP64 header without projected parameter fields whose bodies call an operation of the table of
the exported `Nat` runtime functions (`Source.Model.NatCallOp`) is taken at the claim with the Nat
arithmetic and the contracts of the table as external calls (`NatExternal.extend`), its bodies
searched with node checks under `BodyProfile.natCallAt`:
`Closing.Input.CountedDropsNatCallModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, with the externals of
the table by `Verdict.natExternalsAt` and the function map without names of the table by
`Closing.Input.contractModuleFunctionsNat_natCallOp`. When a body of the module calls the Nat
arithmetic of `lean.h` (`Calls.callsNatArith`: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.mod`), its lowered functions are call targets too (`Calls.natArithNode?`,
`Calls.natArithSelection`), the function map is `Closing.Input.contractModuleFunctionsNat`, the
runtime adds the Nat arithmetic contracts (`NatArithRun.extend`), and the claim is
`NatArithModuleCallRefines`, from `Closing.Input.CalleeEntryReady.natArithModuleCallRefines_linked`,
or at the header `HeaderNatArithModuleCallRefines`, from `natArithModuleCallRefinesOver_linked`;
such a module needs no comparison. A module where a body calls `Nat.mod` (whose contract those two
claims exclude by their premise `noMod`) or has a nonpersistent increment is certified with count
steps (`BodyModule.validateAt` at `counted = true`, every body passing
`ContractLine.checkCounted [] []`), with the Nat arithmetic at the claim
`CountedNatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked`, which takes every
kind. A module with drops at the LP64 header without projected parameter fields whose bodies call
the `Int` arithmetic of `lean.h`, the remainders `Int.emod` and `Int.tmod` included, maybe
`Int.ofNat` and the `Int` comparisons of the contract registry, and no other function of `Int`
(`callsIntOther`) is certified with count steps, its bodies searched with node checks under
`BodyProfile.intArithAt` at the ghost `MpzGhost.withMalloc`, its kinds selected with their program
facts (`IntArithRun.SliceCore`, `Calls.intArithSelection` at `core`), at the claim
`Closing.Input.CountedDropsIntArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsIntArithModuleCallRefines_linked`. When a body of the
module calls the `Int` arithmetic of `lean.h` whose calls build their results
(`Calls.callsIntArith`: `Int.neg`, `Int.add`, `Int.sub`, `Int.mul`, `Int.tdiv`,
`Int.ediv`), at the LP64 header, without count steps and without the Nat arithmetic, its lowered
functions are call targets (`Calls.intArithNode?`, `Calls.intArithSelection`), the function map is
`Closing.Input.contractModuleFunctionsInt`, the runtime adds the `Int` arithmetic contracts
(`IntArithRun.extend`), and the claim is `IntArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.intArithModuleCallRefines_linked`; such a module needs no comparison
either. When the bodies of such a module read closed terms through their once cells
(`moduleReads`, the first read of each closed term), the table `f.certified.cells` holds the cells of
the reads, the bodies are searched with the once targets of the reads (`Once.targetE`) over
`Closing.Input.contractModuleCellFunctionsInt`, the function map without the names of the cells
(`CalleeBodyReadyWith` at that table), and the claim is `IntArithOnceModuleCallRefines` at every map
of values of the cells, from the caller worlds where the cells are warm, from
`Closing.Input.CalleeEntryReady.intArithOnceModuleCallRefines_linked` with the callee of each
member by `Closing.Input.CalleeEntryReady.onceCallee`. The same holds for a module with the Nat
arithmetic without count steps, over `Closing.Input.contractModuleCellFunctionsNat`, with the claim
`NatArithOnceModuleCallRefines` from
`Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefines_linked`, at the inline-closure header
`HeaderNatArithOnceModuleCallRefines` from
`Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked` (at the arguments of
`ContractHeader.claimBaseArgs`). With count steps the claim is
`CountedNatArithOnceModuleCallRefines` (at the inline-closure header
`HeaderCountedNatArithOnceModuleCallRefines`) from
`Closing.Input.CalleeEntryReady.natArithOnceModuleCallRefinesOver_linked` at `counted = true`,
whose bodies pass `ContractLine.checkCounted`. A module without the arithmetic of `lean.h` and
without count steps reads its closed terms over `Closing.Input.contractModuleCellFunctions`, with
the claim `ContractOnceModuleCallRefines` at the LP64 header and
`HeaderContractOnceModuleCallRefines` at the inline-closure header, both from
`Closing.Input.CalleeEntryReady.contractOnceModuleCallRefinesTied_linked`. At the inline-closure
header, when a member has an object `cases` on a parameter (`ContractOnceShaped`), every member is
certified by the counted shaped validator at the shape context of its name in the signature of the
module, and the claim is `HeaderContractOnceShapedModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`; a module with callees
may also read no closed term, at the empty table of once cells, and its members may case on
several parameters (`Module.ShapedMember.others`). When its bodies read ground
statics too (`Statics.staticReads`, simple ground declarations that the C file stores as statics),
the table `f.certified.module_statics` holds them, with the closed terms that the fields of their
constructor statics name (`Statics.closeReads`, at the declarations `recorded` of the recording),
the bodies are searched with the statics and the once targets over
`Closing.Input.contractModuleTableFunctions`, the function map without the names of both tables,
and the claim is `ContractTablesModuleCallRefines` at every map of values of the cells, from the
caller worlds where the statics are placed and the cells are warm (`Closing.TablesWarm`), from
`Closing.Input.CalleeEntryReady.contractTablesModuleCallRefines_linked` with the callee of each
member by `Closing.Input.CalleeEntryReady.tablesModuleCallee`. With count steps and drops at
the LP64 header, without projected fields, the `Array` table, the calls of the table, self tail
calls and the `Int` arithmetic of `lean.h` beside `Int.natAbs`, and with `Int.ofNat` only with
the Nat or the `Int` arithmetic (`dropsTables`), a module whose bodies read ground statics or
closed terms takes both tables the same way, with the bodies certified at drops: no `let` whose
local a body drops or passes to a call of the module calls a name of the tables
(`warmBigLetsModule`, decided by the kernel), and
the claim is `CountedDropsTablesModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefines_linked`, with the Nat
arithmetic `CountedDropsNatArithTablesModuleCallRefines` over
`Closing.Input.contractModuleTableFunctionsNat`, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithTablesModuleCallRefines_linked`, with the
`Int` arithmetic `CountedDropsIntArithTablesModuleCallRefines` over
`Closing.Input.contractModuleTableFunctionsInt`, from
`Closing.Input.CalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked`, which also
gives, at the inline-closure header, the `Int` arithmetic over the data runtime layers of
`dispatcherBase` at the generated-main projection identifiers
(`HeaderCountedDropsIntArithTablesModuleCallRefines`, the one route with drops and the `Int`
arithmetic at that header). A module without count steps and drops whose bodies read closed
terms and call a remainder of the `Int` arithmetic (`Int.emod`, `Int.tmod`), whose calls the route
takes only with drops, and no Nat arithmetic, `Int.ofNat` or other function of `Int`, takes this
route too, its bodies certified with count steps and drops (`remainderCells`). With no once
cells, when the kernel passes the checks of the pointer globals of the statics (`groundReadCheck`),
of their string and constructor values (`groundValueCheck`) and of the object types of their names
at the members (`tableObjectsCheck`), the claim is instead `ContractTablesValueInitialRuns`, from
the initial memory of the program and the initial source state, with no premise about the caller
world (`Closing.Input.contractTablesValueInitialRuns_of_refines`). A module whose bodies call an
operation of the `Array` table (`ArrayHeader.callsArray`) and not `Int.ofNat`, with or without
count steps and drops, also with calls of functions of header rows, when the caller gives the proof
of the externals of the table (the hook
`arrayExternals?` of `certify`), is certified with drops under `BodyProfile.contractArray` at the
runtime `EndToEnd.contractArrayRuntime` of the headed ghost of `MpzGhost.withMalloc` (at the
inline-closure header `BodyProfile.headerArrayDrops` at `EndToEnd.headerContractArrayRuntime`), on
the witness with node checks (its `arrayCall` nodes check the calls of the table), over
`Closing.Input.contractModuleFunctionsNat`: every body passes `immediateBigLets` at the locals that
it drops or passes to a call of the module, no link of a header row names an operation of the
table (`Closing.Input.notLinked_of_all`, by kernel reduction), the program defines the C function
of no operation of the table other than the reads and the owned reads `getInternal`, `uget`,
`getBang` and `thunkGet` (`ArrayCall.definesOps` at `ArrayCall.readOp`, by kernel reduction), and
the claim is
`CountedContractArrayModuleCallRefines` (at the inline-closure header
`HeaderCountedContractArrayModuleCallRefines`), from
`Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOver_linked`; when a body
has a self call in tail position, from `countedContractArrayModuleCallRefinesOverWith_linked` at
`tails = true`, with those bodies certified at a `hole` at each such call. With drops and
the Nat arithmetic at the LP64 header, a definition alone whose calls of itself are self calls in
tail position (`tailAlone`) is certified over `Closing.Input.contractCellFunctions`, which has no
function at its name, with no call target for its declaration: the search leaves a `hole` at each
self call, and one kernel evaluation of `BodyModule.checkAtWith` with one of
`BodyProfile.checkSelfTails` certifies the body at `tails = true`
(`BodyModule.checkAtWith_sound_selfTails`). The claim is
`Closing.Input.CountedDropsNatArithModuleCallRefines` of the module of the declaration, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked` with the callee of
`Closing.Input.CalleeEntryReady.countedTailCallee`, and when its `let`s fail
`countedBigLetsModule` and the module passes `deepSetsModule` (`fields`),
`EndToEnd.DeepSetsNatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked` with the same callee.
The same holds at a module of several definitions without reads, one of whose bodies makes self
calls in tail position (`SelfTail.tailCalls`): every member is certified at `tails = true` over
`Closing.Input.contractModuleFunctionsNat`, with call targets at the members, the search leaving a
`hole` only at the self calls in tail position, and the claim
`Closing.Input.CountedDropsNatArithModuleCallRefines` is from
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked` with the callees
of `Closing.Input.CalleeEntryReady.countedCalleeWith` and the distinct names of the declarations and
of their parameters decided by the kernel; with the deep sets (`fields`) the claim
`EndToEnd.DeepSetsNatArithModuleCallRefines` is from
`Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked` with the same
callees and names. When the bodies of such a module call an operation of the table of the exported
`Nat` runtime functions (`natCalls`), every member is certified at `tails = true` under
`BodyProfile.natCallAt` over `NatExternal.extend`, and the claim
`Closing.Input.CountedDropsNatCallModuleCallRefines` is from
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked` with the same
callees and names and the arguments of the table of the module claim with the calls of the table,
also at a module of one definition, which the route alone over `Closing.Input.contractCellFunctions`
does not take with the calls of the table. At the claims with count steps and drops
(`EndToEnd.CountedDropsModuleCallRefines`, `HeaderCountedDropsModuleCallRefines`,
`Closing.Input.CountedDropsNatArithModuleCallRefines`, `HeaderCountedDropsNatArithModuleCallRefines`
and `Closing.Input.CountedDropsNatCallModuleCallRefines`), when every parameter of `f` has a scalar
type, the claim is `f.certified.counted` and `f.certified.refines` is its form from the initial memory
of the program and the empty source heap, with no premise about the caller
(`DropsInitialClaim.add`). `attempt` runs `certify` and keeps its error, which
`rejection` adds to the rejection of a candidate that the route does not take (a member whose
witness has holes under the contract profile, such as a member that calls an extern without a
contract or a header row); `keptFailure` keeps that error in the rejection that the decision without
the shaped routes gives a candidate at the inline-closure header.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The claim of a plan from its premises, with the claims that follow from it: at the initial memory, at the
stored cells and at the owned locals beside the big numbers. -/
def stateClaim (request : Request) (plan : Plan) (table : Table) (bodies : Bodies) (names : Names)
    (premises : Premises) (shapedOnce : Bool) : TermElabM (Array (Name × Nat)) := do
  let { hooks, context, header, released, .. } := request
  let { declarations, declarationsE, ns, costs, inputE, programE, first, members, membersE, globalsE,
        arrayNodup?, arrays, array, counted, drops, natArith, intArith, natCalls, fields, scalar,
        markedTables, tailMembers, statics, reads, once, tables, readsDropsRoute, .. } := plan
  let { staticsE, cellsE, natAbsTables, functionsE, targets, .. } := table
  let { claim, claimTheorem, refinesName, reachedName?, .. } := names
  let { claimType, arguments, bigLetsE, setsE, marksE, .. } := premises
  let mut { costs, .. } := bodies
  let value := table.value
  let declarationOf := mkConst ``Closing.Input.declaration
  -- `declaration ∈ members.map Input.declaration` at the declaration of `f`, the head of the list.
  let firstDeclaration := mkApp declarationOf first.input
  let declarationType ← inferType firstDeclaration
  let tail ← mkListLit declarationType
    (members.toList.tail.map fun member => mkApp declarationOf member.input)
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) declarationType firstDeclaration tail
  -- At `readsDropsRoute`, `bigLets` of the rest after the field reads, decided by the kernel.
  let tailArguments :=
    #[firstDeclaration, mem, mkApp (mkConst ``Closing.Input.code) first.input, value first] ++
      (if readsDropsRoute then #[bigLetsE] else #[]) ++
      #[mkApp (mkConst ``Closing.Input.function) first.input, Module.lookupOf first]
  let (type, proof) ← if once || tables then
      -- For every map `value` of the closed terms read to source values and every proof `typed`
      -- of their types, at the once statics of the conclusion (its second argument).
      withLocalDeclD `value (← binderAt claimType arguments) fun valueE => do
      withLocalDeclD `typed (← binderAt claimType (arguments.push valueE)) fun typedE => do
        let all := arguments ++ #[valueE, typedE] ++ tailArguments
        let conclusion ← Meta.instantiateForall claimType all
        -- The statics are the fifth argument from the end of every once claim.
        let conclusionArguments := conclusion.getAppArgs
        -- With shaped members, the shapes follow the statics.
        let some onceStaticsE := conclusionArguments[conclusionArguments.size -
            (if shapedOnce then 6 else 5)]?
          | throwError "unexpected claim {conclusion}"
        let shapesE := (conclusionArguments[conclusionArguments.size - 5]?).toArray
        let type := if tables then mkAppN (mkConst claim)
            ((if markedTables then #[marksE] else #[]) ++
              #[programE, membersE, staticsE, cellsE, valueE, declarationsE,
                mkConst (ns ++ `function), mkConst (ns ++ `declaration), mkConst (ns ++ `code)])
          else mkAppN (mkConst claim)
            (#[programE, onceStaticsE] ++ (if shapedOnce then shapesE else #[]) ++
              #[declarationsE, mkConst (ns ++ `function), mkConst (ns ++ `declaration),
                mkConst (ns ++ `code)])
        return (← mkForallFVars #[valueE, typedE] type,
          ← mkLambdaFVars #[valueE, typedE] (mkAppN (mkConst claimTheorem) all))
    else
      pure (mkAppN (mkConst claim)
        ((if released then #[toExpr arrays] else if array then #[marksE] else #[]) ++
          #[programE, declarationsE] ++ (if fields then #[setsE] else #[]) ++
          #[mkConst (ns ++ `function), mkConst (ns ++ `declaration), mkConst (ns ++ `code)]),
        mkAppN (mkConst claimTheorem) (arguments ++ tailArguments))
  -- With ground statics and no once cells: the claim from the initial memory of the program
  -- (`Closing.Input.contractTablesValueInitialRuns_of_refines` at the claim `proof`), with the
  -- strings of the statics whose pointer globals hold a string (`pointerGroundValue?` with fuel 1,
  -- as the kernel's checks read them), when the kernel passes those checks.
  let strings := if !tables then [] else
    let items := (context.evaluation.fileUnit Config.lp64).items
    statics.toList.filterMap fun (name, cName) =>
      match EmitC.ToClight.pointerGroundValue? items 1 cName with
      | some (.string data) => some (name, data)
      | _ => none
  if tables && !drops && reads.isEmpty then
    let stringsE := toExpr strings
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let entryType ← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]
    let tableE := mkApp2 (mkConst ``Eq.refl [Level.one])
      (mkApp (mkConst ``List [.zero]) entryType) staticsE
    let recordedE ← mkAppM ``Array.toList #[mkApp
      (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
      (mkApp (mkConst ``Recording.internalized) context.recordE)]
    let functionE := mkConst (ns ++ `function)
    let declarationE := mkConst (ns ++ `declaration)
    let codeE := mkConst (ns ++ `code)
    let initialType := mkAppN (mkConst ``ContractTablesValueInitialRuns)
      #[programE, recordedE, staticsE, stringsE, declarationsE, functionE, declarationE, codeE]
    let initialValue := mkAppN
      (mkConst ``Closing.Input.contractTablesValueInitialRuns_of_refines)
      #[inputE, staticsE, toExpr statics.toList, tableE, checked, stringsE, checked, membersE,
        checked, declarationsE, functionE, declarationE, codeE, proof]
    let initial ← attemptOr
      (some <$> hooks.addTheorem refinesName initialType initialValue
        (initialDoc ns context.f (ns ++ `declaration)))
      fun error => do
        stepFails (refinesName.appendAfter " (from the initial memory)") error
        return none
    if let some heartbeats := initial then
      return costs.push (refinesName, heartbeats)
  costs := costs ++ (← DropsInitialClaim.add hooks refinesName reachedName? scalar inputE
    (mkConst (ns ++ `declaration)) type proof
    ((if released then ReleasedRoute.refinesDoc header arrays ns context.f (ns ++ `declaration)
      else if array then arrayRefinesDoc header ns context.f (ns ++ `declaration)
      else refinesDoc header ns context.f (ns ++ `declaration) natArith counted intArith drops
        (!reads.isEmpty) tables fields natCalls natAbsTables markedTables) ++
        (if readsDropsRoute then " The body reads fields in front of its checked drops: \
          `Closing.Input.CalleeEntryReady.countedDropsNatArithReadsCallRefines_linked`, with the \
          member certified on the rest after the reads \
          (`ContractLine.readPrefixRest`)." else "") ++
        (if tailMembers then s!" The bodies' self calls in tail position restart their \
          functions at their start: \
          `{claimTheorem.replacePrefix `CertiLean.EndToEnd .anonymous}`, with the members \
          certified at `tails = true` (`Closing.Input.CalleeEntryReady.countedCalleeWith`) and \
          the distinct names of the declarations and of their parameters decided by the kernel."
          else "")))
  -- With both tables and checked drops: the reached claim at a reached memory with the cells
  -- stored (`ContractCells.addCounted`), when the call route certifies the initializer of every
  -- cell.
  if tables && !reads.isEmpty then
    costs := costs ++ (← ContractCells.addCounted hooks context reads statics strings inputE)
  -- With once cells: the claim from the initial memory with the cells stored
  -- (`ContractCells.add`), when the call route certifies the initializer of every cell.
  if once then
    costs := costs ++ (← ContractCells.add hooks context reads inputE)
  -- On the linked drops route, the claim at the owned locals beside the big numbers
  -- (`OwnedBigClaim.add`), when the kernel accepts it.
  if claimTheorem == ``Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked then
    if let some definition := context.members.head?.bind (context.evaluation.definitions[·]?) then
      let programM := mkApp (mkConst ``Closing.Input.program) first.input
      let targetsM ←
        mkListLit (mkApp2 (mkConst ``CallTarget) programM functionsE) (targets programM)
      let nodup? ← arrayNodup? first.input
      if let some heartbeats ← OwnedBigClaim.add hooks ns context.f definition.declaration
          members declarations first.input first.ready arguments programM functionsE targetsM
          fun entry entryHeap =>
            return (← memberRuntimeProfile drops header first.input programM globalsE entry
              entryHeap natArith intArith natCalls nodup?).2 then
        costs := costs.push (ns ++ `owned_big, heartbeats)
  return costs

/--
The contract module route for `f` (see the module docstring), with the inline-closure header if
`header`, the header nodes `headers` of the module (`Calls.lineHeaders`) and their links `linksE`
with the proof `linkedE` of `∀ link ∈ links, Header.ExternLink link.1 link.2`, and the once reads
`reads` of the bodies (`moduleReads`), which the route takes with the `Int` arithmetic of `lean.h`,
with its Nat arithmetic, and without them and without count steps, at the LP64 header with the
ground statics that the bodies read (`Statics.staticReads`) too, as with count steps and drops at
`dropsTables`. It adds the inputs, readiness theorems and `CalleeBodyReady` theorems of the members
and `f.certified.refines` (with `f.certified.counted` at the claims of
`DropsInitialClaim.initialHeads` when every parameter of `f` has a scalar type), and returns the
names of the theorems with the kernel's heartbeats. It throws when a member is not of the line route
or when the body validator certifies a member's body on neither the witness without node checks nor
the witness with them. With the hook `arrayExternals?`, which builds the proof of
`ArrayCallees.Externals` of the program from the proof that its definition names are distinct, it
takes a module with count steps whose bodies call an operation of the `Array` table (see the module
docstring). The table of the ground statics is closed under the fields of their constructor statics
at the declarations `recorded` (`Statics.closeReads`). The certificates live under `ns?` when it is
given (the inputs of the members prepared there), else under `f.certified`. With `released` the claim is
`f.certified.released`, the one with releases of owned objects of any kind (`ReleasedRoute`), over
body facts `released_ready`; with `beside` no claim at the reached memories is added. -/
def certifyWithRoots (memberRoots : List Name) (hooks : Module.Hooks) (context : Module.Context)
    (header : Bool) (headers : List Calls.HeaderNode) (linksE linkedE : Expr) (reads : List Once.Read)
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr))
    (recorded : Array (Decl .impure)) (shapedOnce : Bool) (ns? : Option Name := none)
    (released beside : Bool := false) :
    TermElabM (Array (Name × Nat)) := do
  let request : Request :=
    { memberRoots, hooks, context, header, headers, linksE, linkedE, arrayExternals?, recorded, ns?,
      released, beside }
  let plan ← plan request reads shapedOnce
  let table ← table request plan
  let bodies ← certifyBodies request plan table shapedOnce
  -- The shaped validator is used exactly when the module has a signature of shapes.
  let shapedOnce := bodies.signatureE?.isSome
  let names := claimOf request plan table shapedOnce
  if plan.tails then return ← tailClaim request plan table bodies names
  let premises ← premises request plan table bodies names shapedOnce
  if plan.builder then return ← builderClaim request plan table bodies names premises
  stateClaim request plan table bodies names premises shapedOnce

/-- Certify without explicit member roots. -/
def certify (hooks : Module.Hooks) (context : Module.Context) (header : Bool)
    (headers : List Calls.HeaderNode) (linksE linkedE : Expr) (reads : List Once.Read := [])
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr) := none)
    (recorded : Array (Decl .impure) := #[]) (shapedOnce : Bool := false) :
    TermElabM (Array (Name × Nat)) :=
  certifyWithRoots [] hooks context header headers linksE linkedE reads arrayExternals? recorded
    shapedOnce

/-- `certifyWithRoots` at the once reads `reads`, the hook `arrayExternals?` and the declarations
`recorded`, with the environment restored when it throws: the names of the theorems with the
kernel's heartbeats, or the error, which says why the route does not take `context.f` (a member's
witness with holes under the contract profile names the member). -/
def attemptWithRoots (memberRoots : List Name) (hooks : Module.Hooks) (context : Module.Context)
    (header : Bool) (headers : List Calls.HeaderNode) (linksE linkedE : Expr) (reads : List Once.Read)
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr))
    (recorded : Array (Decl .impure)) :
    TermElabM (Except String (Array (Name × Nat))) := do
  let env ← getEnv
  let pass (released beside shapedOnce : Bool) := certifyWithRoots memberRoots hooks context header
    headers linksE linkedE reads arrayExternals? recorded (shapedOnce := shapedOnce)
    (released := released) (beside := beside)
  -- The other claims of the route, with no claim at the reached memories when `beside` is set.
  let others (beside : Bool) : TermElabM (Except String (Array (Name × Nat))) := do
    attemptOr (limits := false) (.ok <$> pass false beside false) fun error => do
      let message ← error.toMessageData.toString
      -- A member with an object `cases` at the inline-closure header: the route with the shaped
      -- validator (`certifyWithRoots` at `shapedOnce`), at the once reads, or at none for a module
      -- with callees (a body alone keeps the single-body routes), keeping the first error when it
      -- fails.
      unless header && (!reads.isEmpty || context.members.length > 1) &&
          (message.splitOn "(`BodyModule.validateShaped`)").length > 1 do
        return .error message
      attemptOr (limits := false) (.ok <$> pass false beside true) fun shapedError => do
        -- Without members that the shaped validator takes, the route fails as before.
        let shapedMessage ← shapedError.toMessageData.toString
        if shapedMessage == message then return .error message
        return .error (message ++ "; with the shaped validator: " ++ shapedMessage)
  -- The claim with releases of owned objects of any kind first, for a module that the other claims
  -- do not take or take with a premise on the arguments (`ReleasedRoute.premiseLeft`), and the
  -- other claims beside it (`ReleasedRoute.beside`).
  let declarations := context.members.filterMap fun i =>
    (context.evaluation.definitions[i]?).map (·.declaration)
  let arrays := arrayExternals?.isSome && declarations.any fun declaration =>
    match declaration.value with
      | .code body => ArrayHeader.callsArray body
      | .extern _ => false
  if ReleasedRoute.takes context.evaluation declarations then
    if ← ReleasedRoute.premiseLeft declarations arrays then
      return ← ReleasedRoute.beside (certileanNamespace env context.f)
        (pass true false false) others (ReleasedRoute.addRefines hooks context.f)
  others false

/-- Try ordinary contract certification without explicit member roots. -/
def attempt (hooks : Module.Hooks) (context : Module.Context) (header : Bool)
    (headers : List Calls.HeaderNode) (linksE linkedE : Expr) (reads : List Once.Read := [])
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr) := none)
    (recorded : Array (Decl .impure) := #[]) :
    TermElabM (Except String (Array (Name × Nat))) :=
  attemptWithRoots [] hooks context header headers linksE linkedE reads arrayExternals? recorded

/-- The text between the reason of a rejection and the error of the route (`rejection`). -/
def failureMark : String := "; the contract module route fails: "

/-- The reason `reason` of the rejection of a candidate of the route, with the error of the
route's `attempt` (`attempt?`) when the route was tried and failed, so that the report names the
member the route does not take: `reason` itself when the route was not tried. -/
def rejection {α : Type} (attempt? : Option (Except String α)) (reason : String) : String :=
  match attempt? with
  | some (.error error) => reason ++ failureMark ++ error
  | _ => reason

/-- The reason `reason` of a rejection without the shaped routes (`certifyRecordedCostingWithMembers`), with
the error of the contract module route that the rejection `first?` with them gives
(`rejection`), so that a candidate at the inline-closure header that the route does not take
keeps the member the route does not take: `reason` itself when `first?` has no such error. -/
def keptFailure (first? : Option String) (reason : String) : String :=
  match first?.map (·.splitOn failureMark) with
  | some (_ :: error :: rest) =>
    if (reason.splitOn failureMark).length > 1 then reason
    else reason ++ failureMark ++ failureMark.intercalate (error :: rest)
  | _ => reason

/-- Why the route states no total for `refinesName`, the claim of `f` in the namespace
`ns = f.certified` of the environment `env`: the claim holds under the contracts of the registry
comparisons; from the initial memory (`ContractTablesValueInitialRuns`) it holds at the objects of
the ground statics; with the ground statics otherwise (the route added the table
`f.certified.module_statics`) it has the premise that they are placed and the once cells read are
warm, and at once reads (the route added the table `f.certified.cells`) the premise that the once
cells read are warm; at the reads of the `Array` table (a claim
`EndToEnd.CountedContractArrayModuleCallRefines`, at the inline-closure header
`EndToEnd.HeaderCountedContractArrayModuleCallRefines`) it holds under the counts, those contracts,
the contracts of the table and of the Nat arithmetic and the read tie. -/
def totalReason (env : Environment) (ns refinesName : Name) : String :=
  if (env.find? refinesName).any (·.type.getAppFn.isConstOf ``ContractTablesValueInitialRuns) then
    s!"the contract module route states no total; {refinesName} holds from the initial memory \
      and the initial source state with the objects of the ground statics read \
      (EndToEnd.ContractTablesValueInitialRuns)"
  else if env.contains (ns ++ `module_statics) then s!"the contract module route states no total; \
    {refinesName} has the premise that the ground statics read are placed and the once cells \
    read are warm (Closing.TablesWarm caller)"
  else if env.contains (ns ++ `cells) then s!"the contract module route states no total; \
    {refinesName} has the premise that the once cells read are warm (OnceStatics.Warm caller)"
  else if let some reason := ReleasedRoute.totalReason? env refinesName then reason
  else if (env.find? refinesName).any fun info => info.type.getForallBody.getAppFn.isConstOf
      ``EndToEnd.HeaderCountedContractArrayModuleCallRefines then
    s!"the contract module route at the reads of the `Array` table at the inline-closure header \
      states no total; {refinesName} holds at the source model with the `Array` calls under the \
      counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic \
      and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)"
  else if (env.find? refinesName).any fun info => info.type.getForallBody.getAppFn.isConstOf
      ``EndToEnd.CountedContractArrayModuleCallRefines then
    s!"the contract module route at the reads of the `Array` table states no total; \
      {refinesName} holds at the source model with the `Array` calls under the counts, the \
      contracts of the registry comparisons, of the table and of the Nat arithmetic and the read \
      tie (`EndToEnd.CountedContractArrayModuleCallRefines`)"
  else s!"the contract module route states no total; {refinesName} holds under the contracts of \
    the registry comparisons"

end CertiLean.Tactic.Certify.ContractModule
