/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedModule
import CertiLean.Runtime.Contract.DropsModule
import CertiLean.Runtime.Contract.BoxDropsModule
import CertiLean.Runtime.Contract.DropsOnceModule
import CertiLean.Runtime.Contract.FieldsModule
import CertiLean.Runtime.Contract.Module
import CertiLean.Runtime.Contract.TablesModule
import CertiLean.Runtime.Contract.TablesInitial
import CertiLean.Tactic.Certify.ArrayHeader
import CertiLean.Tactic.Header.IntArithDropsModule
import CertiLean.Tactic.Certify.ContractArrayModule
import CertiLean.Tactic.Certify.ContractOnceShaped
import CertiLean.Tactic.Certify.DropsInitialClaim
import CertiLean.Tactic.Certify.IntArithCalls
import CertiLean.Tactic.Certify.NatAbsCalls
import CertiLean.Tactic.Certify.NatArithCalls
import CertiLean.Tactic.Certify.NatToIntCalls
import CertiLean.Tactic.Certify.Once
import CertiLean.Tactic.Certify.OwnedBigClaim
import CertiLean.Tactic.Certify.SelfTail
import CertiLean.Tactic.Certify.WarmModule
import CertiLean.Tactic.Header.Contract
import CertiLean.Tactic.Header.IntArithDropsTables
import CertiLean.Tactic.Header.IntArithMarkedTables
import CertiLean.Tactic.Header.IntArithModule
import CertiLean.Tactic.Header.IntArithOnceModule
import CertiLean.Tactic.Header.NatArithOnceModule
import CertiLean.Tactic.Header.NatArithCountedModule
import CertiLean.Tactic.Header.NatArithDropsHeader
import CertiLean.Tactic.Header.ObjectTagDrops
import CertiLean.Tactic.Header.NatArithDropsModule
import CertiLean.Tactic.Header.NatAbsDropsTables
import CertiLean.Tactic.Header.NatAbsNatArithTables
import CertiLean.Tactic.Header.NatIntArithTables
import CertiLean.Tactic.Header.NatArithDropsTables
import CertiLean.Tactic.Header.NatArithDropsTail
import CertiLean.Tactic.Header.NatArithFieldsTail
import CertiLean.Tactic.Header.NatArithFieldsModule
import CertiLean.Tactic.Header.NatArithModule
import CertiLean.Tactic.Header.NatCallDropsModule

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
`ContractLine.check [] []`, and one of them calls a comparison of the registry or the Nat
arithmetic of `lean.h` (`ContractHeader.callsContract`) or, in a module of more than one
declaration, `Int.ofNat`. Its members are those
of the module route (`Module.members?`), with their inputs and readiness theorems for the line
route (`Module.addMembers`), evaluated with the inline-closure header when a body of the module
projects or unboxes an object (`Module.projects`), as on the single-declaration contract route.
Each member's body is certified at every entry world and entry heap by one kernel evaluation of
`BodyModule.validate` under the contract profile (`ContractHeader.runtimeProfileOf`, at the
header of the input's certificate), over the function map `Closing.Input.contractModuleFunctions`
and a call table with one target per member, then the header targets and the comparison, `ofNat`
and `ofInt` targets of the single-declaration route (`BodyModule.validate_sound`).
`f.certified.refines` states `ContractModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.contractModuleCallRefines_linked`, or at the header
`HeaderContractModuleCallRefines`, from `contractModuleCallRefinesTied_linked` at the data runtime
layers over `dispatcherBase` at the generated-main projection identifiers (`headerRuntime`).
When a body of the module calls `Int.ofNat`, the lowered `lean_nat_to_int` is a call target
(`Calls.natToIntNode?`, selected in the function map); with count steps only a module with drops at
the LP64 header takes it, at the claim with the Nat arithmetic (whose selection of kinds may be
empty), from `Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked`, or
when a body calls the `Int` arithmetic below, at the claim with the `Int` arithmetic. A
module with drops at the LP64 header without projected parameter fields whose bodies call an
operation of the table of the exported `Nat` runtime functions (`Source.Model.NatCallOp`) is taken
at the claim with the Nat arithmetic and the contracts of the table as external calls
(`NatExternal.extend`), its bodies searched with node checks under `BodyProfile.natCallAt`:
`Closing.Input.CountedDropsNatCallModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, with the externals
of the table by `Verdict.natExternals` and the function map without names of the table by
`Closing.Input.contractModuleFunctionsNat_natCallOp`. When a
body of the module calls the Nat arithmetic of `lean.h` (`Calls.callsNatArith`: `Nat.add`,
`Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`), its lowered functions are call targets too
(`Calls.natArithNode?`, `Calls.natArithSelection`), the function map is
`Closing.Input.contractModuleFunctionsNat`, the runtime adds the Nat arithmetic contracts
(`NatArithRun.extend`), and the claim is `NatArithModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.natArithModuleCallRefines_linked`, or at the header
`HeaderNatArithModuleCallRefines`, from `natArithModuleCallRefinesOver_linked`;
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
of no operation of the table other than the reads (`ArrayCall.definesOps`, by kernel reduction),
and the claim is `CountedContractArrayModuleCallRefines` (at the inline-closure header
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

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd
open CertiLean.Tactic

/--
The proof of `NatExternal.Externals` of the program `programE`: `NatCallOp.rec` with one case per
operation of the table of the exported `Nat` runtime functions, in constructor order, each by
`Or.inl` or `Or.inr` of `Eq.refl` after one kernel reduction of the definition of the program at
the C name of the operation (`functionAt`), which the kernel checks when the theorem that uses it
is added. A program that defines an operation with another function fails that check.
-/
def natExternals (programE : Expr) : TermElabM Expr := do
  let opType := mkConst ``Source.Model.NatCallOp
  let .forallE _ _ body _ ← unfoldDefinition
      (mkApp (mkConst ``Tactic.Header.NatExternal.Externals) programE)
    | throwError "`NatExternal.Externals` is no statement about every operation of the table"
  let some (.inductInfo table) := (← getEnv).find? ``Source.Model.NatCallOp
    | throwError "no table of the exported `Nat` runtime functions"
  let case (op : Name) : TermElabM Expr := do
    let statement := body.instantiate1 (mkConst op)
    let_expr Or isNone isSome := statement
      | throwError "the case of {op} is no disjunction{indentExpr statement}"
    let_expr Eq _ fundefE noneE := isNone
      | throwError "the case of {op} is no equation{indentExpr isNone}"
    let_expr Eq _ _ someE := isSome
      | throwError "the case of {op} is no equation{indentExpr isSome}"
    if (← Body.kernelWhnf fundefE).isAppOf ``Option.none then
      return mkApp3 (mkConst ``Or.inl) isNone isSome
        (← mkExpectedTypeHint (← mkEqRefl noneE) isNone)
    return mkApp3 (mkConst ``Or.inr) isNone isSome
      (← mkExpectedTypeHint (← mkEqRefl someE) isSome)
  let motive := Expr.lam `op opType body .default
  let cases ← table.ctors.toArray.mapM case
  return .lam `op opType
    (mkAppN (mkConst ``Source.Model.NatCallOp.rec [Level.zero]) (#[motive] ++ cases ++ #[.bvar 0]))
    .default

end CertiLean.Tactic.Certify.Verdict

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether the contract module route certifies the module of the bodies `bodies` with count
steps: a body fails `ContractLine.check [] []` (a nonpersistent `inc` or a decrement) or calls
`Nat.mod`, whose contract the claims without count steps exclude (their premise `noMod`). `certify`
takes such a module only when no body calls `Int.ofNat`. -/
def countSteps (bodies : List (Code .impure)) : Bool :=
  bodies.any (Calls.callsNatArith .mod) || bodies.any fun body => !ContractLine.check [] [] body

/-- Whether a body calls a function of `Int` or of a signed fixed-width integer type (`Int8`,
`Int16`, `Int32`, `Int64`, `ISize`) other than `Int.ofNat` (`Module.codeCalls`, by the canonical
name). -/
def callsInt (body : Code .impure) : Bool :=
  (Module.codeCalls body).any fun name =>
    Source.canonical name != ``Int.ofNat &&
      [`Int, `Int8, `Int16, `Int32, `Int64, `ISize].contains (Source.canonical name).getRoot

/-- Whether a body calls a function of `Int` or of a signed fixed-width integer type other than
`Int.ofNat`, the `Int` comparisons of the contract registry (`CallResultType.contractNames`), the
`Int` arithmetic of `lean.h` (`Calls.intArithNames`, the remainders included) and the names
`allowed`. -/
def callsIntOther (body : Code .impure) (allowed : List Name := []) : Bool :=
  (Module.codeCalls body).any fun name =>
    Source.canonical name != ``Int.ofNat && !allowed.contains name &&
      !CallResultType.contractNames.contains (Source.canonical name) &&
      [`Int, `Int8, `Int16, `Int32, `Int64, `ISize].contains (Source.canonical name).getRoot &&
      !(EmitC.IntArithClight.Kind.all.any fun kind => (Calls.intArithNames kind).contains name)

/-- Whether a body calls a remainder of the `Int` arithmetic of `lean.h` (`Int.emod`, `Int.tmod`:
a kind whose calls return the first argument itself on a zero divisor, `IntArithClight.Kind.builds`
false), which `ContractHeader.callsContract` leaves out (`Calls.callsIntArith`). -/
def callsIntRemainder (body : Code .impure) : Bool :=
  EmitC.IntArithClight.Kind.all.any fun kind => !kind.builds && Calls.callsIntArith kind body

/-- Whether `name` is a name of the `Int` arithmetic of `lean.h` (`Calls.intArithNames`, the
remainders included). -/
def intArithName (name : Name) : Bool :=
  EmitC.IntArithClight.Kind.all.any fun kind => (Calls.intArithNames kind).contains name

/-- Whether a full application with arguments of a body (`Module.codeCalls`) calls a comparison of
the contract registry (`CallResultType.contractNames`, by the canonical name). -/
def callsComparison (body : Code .impure) : Bool :=
  (Module.codeCalls body).any fun name =>
    CallResultType.contractNames.contains (Source.canonical name)

/-- Whether a full application with arguments of the body `code` takes as an argument the local of
a once read (`Once.onceRead?` by the function table `functions`) before it, or one of the locals
`reads`, in every arm of its `cases`, in the bodies of its join points and local functions and
after its stores and reference-count nodes: a comparison of a closed term read through a once
cell, which the call route at once reads does not take. -/
partial def comparesOnceRead (functions : EmitC.Resolve.FunctionTable) (reads : List FVarId) :
    Code .impure → Bool
  | code@(.let declaration next) =>
      (match declaration.value with
        | .fap _ arguments => arguments.any fun
            | .fvar id => reads.contains id
            | _ => false
        | _ => false) ||
        comparesOnceRead functions
          (if (Once.onceRead? functions code).isSome then declaration.fvarId :: reads else reads)
          next
  | .fun declaration next _ | .jp declaration next =>
      comparesOnceRead functions reads declaration.value || comparesOnceRead functions reads next
  | .cases cases =>
      cases.alts.any fun alternative => comparesOnceRead functions reads alternative.getCode
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ =>
      comparesOnceRead functions reads next
  | .jmp .. | .return _ | .unreach _ => false

/-- Whether the contract module route takes the definition `index` of `evaluation` with the module
of the definition alone (`Module.members?` with `alone`): its body calls itself
(`Module.callsItself`); or it fails `ContractLine.checkCounted [] []` (it decrements an object, or
has another node outside that test) and calls no function of `Int` or of a signed fixed-width
integer type other than `Int.ofNat`, the `Int` comparisons of the contract registry and the `Int`
arithmetic of `lean.h` (`callsIntOther`: such a body stays at the dispatcher,
whose rows take its other comparisons and conversions), so that of the cases of `candidate` only the
one with drops (`ContractLine.checkCountedWith true [] []`) can take it; or it has count steps
(`countSteps`), calls an operation of the `Array` table (`ArrayHeader.callsArray`) and no such
function of `Int` (`callsInt`): the route at the reads of the table (`array` in `certify`), which
certifies it with drops also when it has none; or it has count steps (`countSteps`), passes
`ContractLine.checkCounted [] []`, reads a closed term through a once cell (`Once.codeReads`),
projects and unboxes no object (`Module.projects`), calls no function of `Int` or of a signed
fixed-width integer type other than `Int.ofNat`, the `Int` comparisons of the contract registry and
the `Int` arithmetic of `lean.h` (`callsIntOther`), and its full applications with arguments
(`Module.codeCalls`) are calls of the comparisons of the contract registry
(`CallResultType.contractNames`), one at least, and of the `Int` arithmetic of `lean.h`
(`intArithName`): the route of both tables (`cellsCounted` and `dropsTables` in `certify`; with
that arithmetic `natIntTables`), which certifies it with drops also when it has none; or it projects
or unboxes an object (`Module.projects`), has count steps (it fails `ContractLine.check [] []`;
outside the first case it passes `ContractLine.checkCounted [] []`, so they are increments and
scalar setters), calls no such function of `Int` (`callsInt`) and calls the Nat arithmetic of
`lean.h` (`Calls.callsNatArith`): the route at the inline-closure header with count steps and the
Nat arithmetic (`EndToEnd.HeaderCountedNatArithModuleCallRefines`), where the contract route of one
body (`ContractHeader.candidate`) takes no count step and the counted claim of the Nat arithmetic of
one body (`EndToEnd.CountedNatArithCallRefines`) is at the LP64 header, which does not project; or
it projects and unboxes no object (`Module.projects`), has no count step
(`ContractLine.check [] []`), its full applications with arguments (`Module.codeCalls`) are calls of
the comparisons of the contract registry (`CallResultType.contractNames`: those of `Nat` and of
`Int`), one at least, and otherwise of functions with a header row (`Source.rowOf?`, such as
`UInt32.decEq`), and it reads a ground static (`Statics.staticReads`) and no closed term
through a once cell (`Once.codeReads`), or it calls an `Int` comparison or passes the local of a
once read to a comparison (`comparesOnceRead`) and reads a closed term through a once cell: the
module of the definition alone at the ground statics (`tables` in `certify`) or at the once cells
(`once`); or it passes the local of a once read to a comparison (`comparesOnceRead`), projects and
unboxes no object, has no count step, and its full applications with arguments are calls of the
comparisons of the contract registry and of the `ofNat` and `ofInt` conversions of the fixed-width
integer types (`Source.Model.ofNatNames`, `Source.Model.ofIntNames`), one of these conversions at
least: the module of the definition alone at the once cells, whose selection takes the conversions
(`selection`); or it passes `ContractLine.checkCountedWith true [] []` (decrements included),
projects and unboxes no object, reads a closed term through a once cell or a ground static, calls
`Int.natAbs` and otherwise only comparisons of the contract registry and the Nat arithmetic of
`lean.h` (`Calls.natArithNames`), and no other function of `Int` (`callsIntOther` at
`Calls.natAbsNames`): the route of both tables with the calls of `Int.natAbs`
(`natAbs` in `certify`); or it reads a closed term through a once cell (also at a projection),
has no count step, calls a remainder of the `Int` arithmetic of `lean.h`
(`callsIntRemainder`) and otherwise only that arithmetic and comparisons of the contract registry:
the route of both tables with drops and that arithmetic (`remainderCells` in `certify`). A
body alone with `Nat` comparisons whose arguments are no once read keeps the call route at once
reads (`ContractOnceCallRefines`). -/
def moduleAlone (evaluation : Evaluation) (index : Nat) : Bool :=
  Module.callsItself evaluation index ||
    match evaluation.definitions[index]? with
    | some definition => match definition.declaration.value with
      | .code code =>
        let calls := (Module.codeCalls code).map Source.canonical
        let noOnce := (Once.codeReads evaluation.functions code).isEmpty
        let intCompares := calls.any [``Int.decEq, ``Int.decLt, ``Int.decLe].contains
        let converts := fun name =>
          Source.Model.ofNatNames.contains name || Source.Model.ofIntNames.contains name
        (!ContractLine.checkCounted [] [] code && !callsIntOther code) ||
          (Module.projects code && !ContractLine.check [] [] code && !callsInt code &&
            EmitC.NatArithClight.Kind.all.any (Calls.callsNatArith · code)) ||
          (countSteps [code] && ArrayHeader.callsArray code && !callsInt code) ||
          (countSteps [code] && ContractLine.checkCounted [] [] code && !noOnce &&
            !Module.projects code && !callsIntOther code &&
            calls.any CallResultType.contractNames.contains &&
            (Module.codeCalls code).all fun name =>
              CallResultType.contractNames.contains (Source.canonical name) || intArithName name) ||
          ((!(Statics.staticReads evaluation.functions code).isEmpty && noOnce ||
              (intCompares || comparesOnceRead evaluation.functions [] code) && !noOnce) &&
            !Module.projects code &&
            ContractLine.check [] [] code && calls.any CallResultType.contractNames.contains &&
            calls.all fun name =>
              CallResultType.contractNames.contains name || (Source.rowOf? name).isSome) ||
          (comparesOnceRead evaluation.functions [] code && !noOnce && !Module.projects code &&
            ContractLine.check [] [] code && calls.any converts &&
            calls.all fun name => CallResultType.contractNames.contains name || converts name) ||
          (ContractLine.checkCountedWith true [] [] code && !Module.projects code &&
            (!noOnce || !(Statics.staticReads evaluation.functions code).isEmpty) &&
            !callsIntOther code Calls.natAbsNames && calls.contains ``Int.natAbs &&
            calls.all fun name =>
              CallResultType.contractNames.contains name || name == ``Int.natAbs ||
                EmitC.NatArithClight.Kind.all.any fun kind =>
                  (Calls.natArithNames kind).contains name) ||
          (callsIntRemainder code && !noOnce &&
            ContractLine.check [] [] code &&
            (Module.codeCalls code).all fun name =>
              CallResultType.contractNames.contains (Source.canonical name) ||
                EmitC.IntArithClight.Kind.all.any fun kind =>
                  (Calls.intArithNames kind).contains name)
      | .extern _ => false
    | none => false

/-- Whether a body of the definitions `members` of `evaluation` calls an operation of the table of
the exported `Nat` runtime functions (`Source.Model.NatCallOp`). -/
def callsNatTable (evaluation : Evaluation) (members : List Nat) : Bool :=
  let natCallNames := Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name
  members.any fun i => (evaluation.definitions[i]?).any fun definition =>
    match definition.declaration.value with
    | .code code => (Module.codeCalls code).any natCallNames.contains
    | .extern _ => false

/-- Whether the definitions `members` of `evaluation` have impure bodies that the contract module
route takes with self calls in tail position: a body fails `ContractLine.checkCounted [] []` and
every body passes `ContractLine.checkCountedWith true [] []` (drops), no body projects or unboxes
an object (`Module.projects`), calls a function of `Int` or of a signed fixed-width integer type
(`callsInt`), a name of `Calls.natToIntNames`, an operation of the table of the exported `Nat`
runtime functions unless `natCalls` or a function of the `Array` table (`ArrayHeader.callsArray`),
a body calls the Nat arithmetic of `lean.h` (`Calls.callsNatArith`) or, if `natCalls`, an
operation of the table, and the `let`s pass `countedBigLetsModule` at `bigResultNames`, or no body
calls the table and the module passes `deepSetsModule` at the lists of `deepSetsOf` and at
`bigResultNames`. -/
def tailBodies (evaluation : Evaluation) (members : List Nat) (natCalls : Bool := false) : Bool :=
  let declarations := members.filterMap fun i => (evaluation.definitions[i]?).map (·.declaration)
  let bodies := declarations.filterMap fun declaration => match declaration.value with
    | .code code => some code
    | .extern _ => none
  let natCallNames := Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name
  let names := bigResultNames declarations
  let callsTable := callsNatTable evaluation members
  bodies.length == members.length &&
    bodies.any (!ContractLine.checkCounted [] [] ·) &&
    bodies.all (ContractLine.checkCountedWith true [] []) &&
    bodies.all (fun code => !Module.projects code && !callsInt code &&
      !ArrayHeader.callsArray code && !(Module.codeCalls code).any (fun name =>
        Calls.natToIntNames.contains name || !natCalls && natCallNames.contains name)) &&
    (bodies.any (fun code => EmitC.NatArithClight.Kind.all.any (Calls.callsNatArith · code)) ||
      callsTable) &&
    (countedBigLetsModule declarations names ||
      !callsTable && deepSetsModule declarations (deepSetsOf declarations names) names)

/-- Whether the contract module route takes the definition `index` of `evaluation` with its self
calls in tail position (`SelfTail.tailCalls`): it reaches no other definition (`Module.members?`
with `alone` is `[index]`), and its body passes `tailBodies`. `certify` takes it at the LP64 header
with drops and the Nat arithmetic, with a `hole` at each self call in tail position
(`BodyProfile.checkSelfTails`), and its claim is
`Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`, or with the deep
sets `Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked`. -/
def tailAlone (evaluation : Evaluation) (index : Nat) : Bool :=
  SelfTail.tailCalls evaluation index && Module.members? evaluation index true == some [index] &&
    tailBodies evaluation [index]

/-- Whether the contract module route takes the definition `index` of `evaluation`, which makes
self calls in tail position (`SelfTail.tailCalls`), in its module (`Module.members?` with
`moduleAlone`) of several definitions, or of one whose body calls an operation of the table of the
exported `Nat` runtime functions (`callsNatTable`), whose bodies pass `tailBodies` with the calls of
the table: `certify` certifies every member at `tails = true`, with
the claim of `Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked`,
with the deep sets
`Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked`, or with the
calls of the table
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked`. -/
def tailModule (evaluation : Evaluation) (index : Nat) : Bool :=
  SelfTail.tailCalls evaluation index &&
    match Module.members? evaluation index (moduleAlone evaluation index) with
    | some members => (members.length > 1 || callsNatTable evaluation members) &&
      tailBodies evaluation members (natCalls := true)
    | none => false

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the contract module route, and then whether its module is evaluated with the inline-closure
header: `f` reaches other definitions with impure bodies (`Module.memberBodies?`), or is the
module of its definition alone (`moduleAlone`: it calls itself, fails
`ContractLine.checkCounted [] []`, or reads ground statics, or once cells with an `Int`
comparison or a comparison of a once read, and calls only `Nat` and `Int` comparisons and
functions with a header row), every
body of the module passes `ContractLine.check [] []` (a body may call a member), or every body
passes `ContractLine.checkCounted [] []` (then `certify` certifies the module with count steps)
or `ContractLine.checkCountedWith true [] []` (with count steps and drops) with the `let`s of
`countedBigLetsModule` at `bigResultNames` (`Closing.Input.CalleeEntryReady.
countedDropsModuleCallRefinesOver_linked`, with the Nat arithmetic
`countedDropsNatArithModuleCallRefines_linked`) or with the projections, calls and `let`s of
`deepSetsModule` at the lists `deepSetsOf` and `bigResultNames`
(`Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked`, with the Nat
arithmetic `deepSetsNatArithModuleCallRefinesOver_linked`),
and one of them calls a comparison of the contract registry or an arithmetic operation
(`ContractHeader.callsContract`), `Int.ofNat` (`Module.codeCalls`) or, with drops, a remainder of
the `Int` arithmetic of `lean.h` (`callsIntRemainder`), also without drops at either header
when a body reads a closed term through a once cell and none calls `Int.ofNat` or another function
of `Int` (`remainderReads`, taken by `remainderCells` of `certify`); a body of a single
declaration that calls `Int.ofNat` is left to the call route at the dispatcher
(`Calls.dispatcherNodes`) unless a body that calls a comparison, an arithmetic operation or a
remainder fails `ContractLine.checkCounted [] []`, no body projects or unboxes an object and no
body calls a function of `Int` or of a signed fixed-width integer type other than `Int.ofNat`, the
`Int` comparisons of the contract registry and the `Int` arithmetic of `lean.h`
(`callsIntOther`; `withDrops`: the validator of the call route leaves a hole at that call, and
`certify` takes the module with drops and `lean_nat_to_int` at the LP64 header, with that `Int`
arithmetic when a body calls it; an `Int16` comparison, another operation or a conversion stays at
the dispatcher, whose rows take it), and the header is taken when
one of them projects or unboxes an object (`Module.projects`). A candidate that the route does not
take, such as a module with count steps (`countSteps`) whose bodies call a name of
`Calls.natToIntNames`, which `certify` rejects, is decided again without the route
(`Declaration.certifyRecordedCosting`), where the call route at the dispatcher may take it. -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name) :
    Option Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.findIdx? (·.declaration.name == f) with
    | some index =>
      let alone := moduleAlone evaluation index
      match evaluation.definitions[index]?, Module.members? evaluation index alone,
          Module.memberBodies? evaluation index alone with
      | some definition, some members, some (_, bodies) =>
        match definition.declaration.value with
        | .code code =>
          let all := code :: bodies
          let declarations := members.filterMap fun i =>
            (evaluation.definitions[i]?).map (·.declaration)
          let ofNat := all.any fun body => (Module.codeCalls body).contains ``Int.ofNat
          let calls := all.any ContractHeader.callsContract
          let intCalls := all.any callsIntOther
          let header := all.any Module.projects
          let withDrops := !header && !intCalls && all.any fun body =>
            (ContractHeader.callsContract body || callsIntRemainder body) &&
              !ContractLine.checkCounted [] [] body
          let remainderReads := !intCalls && !ofNat && all.any callsIntRemainder &&
            all.any fun body => !(Once.codeReads evaluation.functions body).isEmpty
          if all.length == members.length && (all.all (ContractLine.check [] []) ||
              all.all (ContractLine.checkCounted [] []) ||
              (all.all (ContractLine.checkCountedWith true [] []) &&
                (countedBigLetsModule declarations (bigResultNames declarations) ||
                  deepSetsModule declarations
                    (deepSetsOf declarations (bigResultNames declarations))
                    (bigResultNames declarations)))) &&
              (!ofNat || members.length > 1 || withDrops) &&
              (ofNat || calls || withDrops || remainderReads) then
            some header
          else none
        | _ => none
      | _, _, _ => none
    | none => none
  | _ => none

/-- The contract candidate with explicit measured members. Empty roots retain `candidate`. -/
def candidateWithRoots (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (memberRoots : List Name := []) : Option Bool :=
  if memberRoots.isEmpty then candidate lp64Compiled? f else
  match lp64Compiled? with
  | some (.ok evaluation) =>
    match evaluation.definitions.findIdx? (·.declaration.name == f) with
    | some index =>
      let alone := moduleAlone evaluation index
      match evaluation.definitions[index]?,
          Module.membersWithRoots? evaluation index memberRoots alone,
          Module.memberBodiesWithRoots? evaluation index memberRoots alone with
      | some definition, some members, some (_, bodies) =>
        match definition.declaration.value with
        | .code code =>
          let all := code :: bodies
          let declarations := members.filterMap fun i =>
            (evaluation.definitions[i]?).map (·.declaration)
          let ofNat := all.any fun body => (Module.codeCalls body).contains ``Int.ofNat
          let calls := all.any ContractHeader.callsContract
          let intCalls := all.any callsIntOther
          let objectTags := all.any fun body => (Module.codeCalls body).contains ``getObjTagNat
          let header := all.any Module.projects || objectTags
          let withDrops := !header && !intCalls && all.any fun body =>
            (ContractHeader.callsContract body || callsIntRemainder body) &&
              !ContractLine.checkCounted [] [] body
          let remainderReads := !intCalls && !ofNat && all.any callsIntRemainder &&
            all.any fun body => !(Once.codeReads evaluation.functions body).isEmpty
          if all.length == members.length && (all.all (ContractLine.check [] []) ||
              all.all (ContractLine.checkCounted [] []) ||
              (all.all (ContractLine.checkCountedWith true [] []) &&
                (countedBigLetsModule declarations (bigResultNames declarations) ||
                  (objectTags && countedBigLetsModuleWithBoxes declarations
                    (bigResultNames declarations)) ||
                  deepSetsModule declarations
                    (deepSetsOf declarations (bigResultNames declarations))
                    (bigResultNames declarations)))) &&
              (!ofNat || members.length > 1 || withDrops) &&
              (ofNat || calls || withDrops || remainderReads) then
            some header
          else none
        | _ => none
      | _, _, _ => none
    | none => none
  | _ => none

/-- The selection of the contract route over the input `inputE` of the evaluation `evaluation`,
with the inline-closure header if `header`: the comparison, `ofNat` and `ofInt` nodes of the
lowered file (`Calls.contractNodes`, `Calls.ofNatNodes`, `Calls.ofIntNodes`), the selection
`Closing.ContractSelection` with no `ofBitVec` kind selected and its slices
(`Closing.ContractSelection.Slices`), and `lean_nat_to_int` not selected
(`Calls.natToIntSelection`): the nodes, the selection, its slices, and the selection of
`lean_nat_to_int` with its slice, selected at the node `natToInt?` when there is one. With the Nat
or `Int` arithmetic (`natArith`) or `lean_nat_to_int` the selection may have no comparison and no
conversion. -/
def selection (evaluation : Evaluation) (inputE programE namesNodupE : Expr) (header : Bool)
    (natArith : Bool := false) (natToInt? : Option Calls.NatToIntNode := none) :
    MetaM (List Calls.ContractNode × List Calls.OfNatNode × List Calls.OfIntNode × Expr × Expr ×
      Expr × Expr) := do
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
  let kindType := mkConst ``Source.ScalarKind
  let ofBitVecSelectedE ← withLocalDeclD `kind kindType fun kind =>
    mkLambdaFVars #[kind] (mkConst ``Bool.false)
  let ofBitVecIdsE ← withLocalDeclD `kind kindType fun kind =>
    mkLambdaFVars #[kind] (mkConst ``EmitC.OfNatClight.sliceIdentifiers)
  let ofBitVecMkE := mkConst ``Contract.OfBitVec.mkIdentifiers
  let decIdsE := mkConst ``Contract.OfBitVec.decIdentifiers
  let ofBitVecSlicesE ← withLocalDeclD `kind kindType fun kind => do
    withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun chosen => do
      mkLambdaFVars #[kind, chosen] (← mkAppOptM ``absurd
        #[none, mkAppN (mkConst ``Contract.OfBitVec.OfBitVecSlice)
            #[programE, kind, mkConst ``EmitC.OfNatClight.sliceIdentifiers,
              mkApp ofBitVecMkE kind, decIdsE],
          chosen, mkConst ``Bool.false_ne_true])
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
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, with the `Int`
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
`Closing.Input.CalleeEntryReady.countedMarkedIntArithTablesModuleCallRefines_linked`, with drops and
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

/-- The documentation of the theorem `CalleeBodyReady` of the body of the member `name` of the
module of `f` on the contract module route, at the inline-closure header if `header`, on the
witness `witness`, with count steps (`CalleeBodyReadyAt ... true []`) if `counted`, with the Nat
arithmetic of `lean.h` if `natArith`, with its `Int` arithmetic if `intArith`, with count steps
and drops (`CalleeBodyReadyWith ... true [] [] false true`) if `drops`, with the calls of the
table of the exported `Nat` runtime functions if `natCalls`, at the reads of the `Array` table
if `array`, and with drops and self calls in tail position (`tails = true`) if `tails`. -/
def bodyReadyDoc (header : Bool) (f name : Name) (witness : Format) (natArith : Bool := false)
    (counted : Bool := false) (intArith : Bool := false) (drops : Bool := false)
    (natCalls : Bool := false) (array : Bool := false) (tails : Bool := false) : String :=
  let ready := if drops && tails then
      "CalleeBodyReadyWith` with count steps, self tail calls and drops (`counted = true`, \
        `tails = true`, `drops = true`"
    else if drops then
      "CalleeBodyReadyWith` with count steps and drops (`counted = true`, `drops = true`"
    else if counted then "CalleeBodyReadyAt` with count steps (`counted = true`" else
    "CalleeBodyReady"
  let validate := if drops && tails then "checkAtWith" else if drops then "validateAtWith"
    else if counted then "validateAt" else "validate"
  let nat := if natCalls then
      " and of the Nat arithmetic of `lean.h` and of the table of the exported `Nat` runtime \
        functions"
    else if natArith && intArith then " and of the Nat and the `Int` arithmetic of `lean.h`"
    else if natArith then " and of the Nat arithmetic of `lean.h`"
    else if intArith then " and of the `Int` arithmetic of `lean.h`" else ""
  let map := if natArith then "contractModuleFunctionsNat"
    else if intArith then "contractModuleFunctionsInt" else "contractModuleFunctions"
  let profile := if array then (if header then "headerArrayDrops" else "contractArray")
    else if drops then
      (if natCalls then "natCallAt"
        else if natArith && intArith then "natIntArithAt"
        else if natArith then (if header then "headerNatArithDrops" else "natArithAt")
        else if intArith then (if header then "headerDropsOver" else "intArithAt")
        else if header then "headerDrops" else "contractWith")
    else if natArith then (if header then "headerNatArith" else "natArith")
    else if intArith then "intArith" else if header then "headerContract" else "contract"
  let base := if header then
      "DataRuntime EndToEnd.dispatcherBase program \
        Program.GeneratedMainInlineHeader.identifiers.projection"
    else "EndToEnd.dispatcher program"
  let runtime := if array then
      s!"EndToEnd.{if header then "headerContractArrayRuntime" else "contractArrayRuntime"} \
        program (MpzGhost.withMalloc entry entryHeap).headed"
    else if drops && natArith && intArith then
      s!"ContractLayer.extend (NatArithRun.extend (IntArithRun.extend ({base}) \
        (MpzGhost.withMalloc entry entryHeap).headed) (MpzGhost.withMalloc entry entryHeap).headed) \
        (MpzGhost.withMalloc entry entryHeap).headed"
    else if drops && natArith then
      s!"ContractLayer.extend ({if natCalls then "NatExternal" else "NatArithRun"}.extend \
        ({base}) (MpzGhost.withMalloc entry entryHeap).headed) \
        (MpzGhost.withMalloc entry entryHeap).headed"
    else if drops && intArith then
      s!"ContractLayer.extend (IntArithRun.extend ({base}) \
        (MpzGhost.withMalloc entry entryHeap).headed) (MpzGhost.withMalloc entry entryHeap).headed"
    else if drops then
      s!"ContractLayer.extend ({base}) (MpzGhost.withWord entry entryHeap).headed"
    else "EndToEnd." ++ ContractHeader.runtimeText header natArith intArith
  s!"The body of `{name}`, a member of the module of `{f}`, is certified over its generated \
    callee (`{ready}`) at every entry world and entry heap, for the runtime \
    `{runtime}` with the contracts of the registry \
    comparisons{nat} and the top-half primitives with the partial applications at the arities of \
    the module, in the module of the declarations `{f ++ `certified ++ `callee}`s with `{f}` and \
    the function map `Closing.Input.{map}`: one kernel evaluation of `BodyModule.{validate}` under \
    the profile `BodyProfile.{profile}` on the witness `{witness}`\
    {if drops && tails then ", with a `hole` at each self call in tail position, and one of \
      `BodyProfile.checkSelfTails` at its holes (`BodyModule.checkAtWith_sound_selfTails`)."
      else s!" (`BodyModule.{validate}_sound`)."}"

/-- The documentation of the theorem `f.certified.body_ready` of the route for the definition of `f`
alone with self calls in tail position (`tailAlone`), on the witness `witness`. -/
def tailBodyReadyDoc (f : Name) (witness : Format) : String :=
  s!"The body of `{f}` is certified with its self calls in tail position over its generated \
    callee (`CalleeBodyReadyWith` with count steps, self tail calls and drops: `counted = true`, \
    `tails = true`, `drops = true`) at every entry world and entry heap, for the runtime \
    `ContractLayer.extend (NatArithRun.extend (EndToEnd.dispatcher program) \
    (MpzGhost.withMalloc entry entryHeap).headed) (MpzGhost.withMalloc entry entryHeap).headed` \
    with the contracts of the registry comparisons and of the Nat arithmetic of `lean.h` and the \
    top-half primitives with the partial applications at the arity of `{f}`, in the module of its \
    declaration alone with the function map `Closing.Input.contractCellFunctions`, which has no \
    function at its name: one kernel evaluation of `BodyModule.checkAtWith` under the profile \
    `BodyProfile.natArithAt` on the witness `{witness}`, with a `hole` at each self call in tail \
    position, and one of `BodyProfile.checkSelfTails` at its holes \
    (`BodyModule.checkAtWith_sound_selfTails`)."

/-- The documentation of the theorem `bodyReady` of the member `name` of the module of `f` whose
bodies make self calls in tail position (`tailMembers`), on the witness `witness`, with the calls
of the table of the exported `Nat` runtime functions if `natCalls`. -/
def tailMemberBodyReadyDoc (f name : Name) (witness : Format) (natCalls : Bool := false) :
    String :=
  s!"The body of `{name}`, a member of the module of `{f}`, is certified with its self calls in \
    tail position over its generated callee (`CalleeBodyReadyWith` with count steps, self tail \
    calls and drops: `counted = true`, `tails = true`, `drops = true`) at every entry world and \
    entry heap, for the runtime `ContractLayer.extend \
    ({if natCalls then "NatExternal" else "NatArithRun"}.extend \
    (EndToEnd.dispatcher program) (MpzGhost.withMalloc entry entryHeap).headed) \
    (MpzGhost.withMalloc entry entryHeap).headed` with the contracts of the registry comparisons \
    and of the Nat arithmetic of `lean.h`\
    {if natCalls then " and of the table of the exported `Nat` runtime functions" else ""} and \
    the top-half primitives with the partial \
    applications at the arities of the module, with the function map \
    `Closing.Input.contractModuleFunctionsNat` of the module: one kernel evaluation of \
    `BodyModule.checkAtWith` under the profile \
    `BodyProfile.{if natCalls then "natCallAt" else "natArithAt"}` on the witness \
    `{witness}`, with a `hole` at each self call in tail position, and one of \
    `BodyProfile.checkSelfTails` at its holes (`BodyModule.checkAtWith_sound_selfTails`)."

/-- The documentation of the claim of the route (`claimNames`) for the declaration `declaration`
of `f` in the namespace `ns`, at the inline-closure header if `header`, with count steps if
`counted`, with the Nat arithmetic of `lean.h` if `natArith`, with its `Int` arithmetic if
`intArith`, with count steps and drops if `drops`, at once reads if `once`, with the ground
statics `f.certified.module_statics` if `tables`, with projected parameter fields if `fields` and
with the calls of the table of the exported `Nat` runtime functions if `natCalls`. -/
def refinesDoc (header : Bool) (ns f declaration : Name) (natArith : Bool := false)
    (counted : Bool := false) (intArith : Bool := false) (drops : Bool := false)
    (once : Bool := false) (tables : Bool := false) (fields : Bool := false)
    (natCalls : Bool := false) (natAbs : Bool := false) (marked : Bool := false) : String :=
  let claim := if tables && drops && natAbs && natArith then
      "CountedDropsNatArithNatAbsTablesModuleCallRefines"
    else if tables && drops && natAbs then "CountedDropsNatAbsTablesModuleCallRefines"
    else if tables && drops && natArith && intArith then
      "CountedDropsNatIntArithTablesModuleCallRefines"
    else if tables && drops && natArith then "CountedDropsNatArithTablesModuleCallRefines"
    else if tables && drops && intArith && marked then
      (if header then "Header" else "") ++ "CountedMarkedIntArithTablesModuleCallRefines"
    else if tables && drops && intArith then
      (if header then "Header" else "") ++ "CountedDropsIntArithTablesModuleCallRefines"
    else if tables && drops then "CountedDropsTablesModuleCallRefines"
    else if tables then "ContractTablesModuleCallRefines"
    else if natCalls then "Closing.Input.CountedDropsNatCallModuleCallRefines"
    else if fields then
      (if header then "Header" else "") ++ "DeepSets" ++
        (if natArith then "NatArith" else "") ++ "ModuleCallRefines"
    else if drops then
      (if natArith then
          (if header then "HeaderCountedDropsNatArithModuleCallRefines"
            else "Closing.Input.CountedDropsNatArithModuleCallRefines")
        else if intArith then "Closing.Input.CountedDropsIntArithModuleCallRefines"
        else if header then "HeaderCountedDropsModuleCallRefines"
        else "CountedDropsModuleCallRefines")
    else
    (if header then "Header" else "") ++ (if counted then "Counted" else "") ++
    (if natArith then "NatArith" else if intArith then "IntArith" else "Contract") ++
    (if once then "Once" else "") ++ "ModuleCallRefines"
  let over := if tables && drops && marked then
      "CountedDropsWarmModuleCallRefinesOn (countedBigArgumentsAt P marks)"
    else if tables && drops then "CountedDropsWarmModuleCallRefinesAtPrims"
    else if tables then "ContractWarmModuleCallRefinesOver"
    else if fields then "DeepSetsContractModuleCallRefinesOver"
    else if natCalls then "CountedDropsModuleCallRefinesAtPrims"
    else if drops then "CountedDropsContractModuleCallRefinesOver"
    else if once then "ContractOnceModuleCallRefinesOver"
    else if counted then "CountedContractModuleCallRefinesOver"
    else if natArith || intArith then "ContractModuleCallRefinesOver"
    else "ContractModuleCallRefinesTied"
  let ghost := if natArith || (drops && (intArith || natAbs)) then "MpzGhost.withMalloc"
    else "MpzGhost.withWord"
  let tied := if drops then
      s!"WithCounts 0 (MpzTied ({ghost} entry entryHeap).headed entry)"
    else if counted then
      "WithCounts 0 (MpzTied (MpzGhost.withWord entry entryHeap) entry)"
    else "MpzTied (MpzGhost.withWord entry entryHeap) entry"
  let counts := if counted then " with the counts of the caller's objects kept (`WithCounts 0`)"
    else ""
  let nat := if natCalls then
      " and the contracts of the Nat arithmetic of `lean.h` and of the table of the exported `Nat` \
        runtime functions"
    else if natArith && natAbs then
      " and the contracts of the Nat and `Int` arithmetic of `lean.h` and of the slow path of \
        `Int.natAbs`"
    else if natArith then " and the contracts of the Nat arithmetic of `lean.h`"
    else if intArith then " and the contracts of the `Int` arithmetic of `lean.h`"
    else if natAbs then
      " and the contracts of the `Int` arithmetic of `lean.h` and of the slow path of `Int.natAbs`"
    else ""
  let base := if header then
      s!"DataRuntime EndToEnd.dispatcherBase {ns ++ `program} \
        Program.GeneratedMainInlineHeader.identifiers.projection"
    else s!"EndToEnd.dispatcher {ns ++ `program}"
  let layer := if natCalls then "NatExternal" else if natArith then "NatArithRun"
    else "IntArithRun"
  let runtime := if drops && natAbs && natArith then
      s!"ContractLayer.extend (NatArithRun.extend (NatAbs.extend (IntArithRun.extend ({base}) \
        ({ghost} entry entryHeap).headed) ({ghost} entry entryHeap).headed) \
        ({ghost} entry entryHeap).headed) ({ghost} entry entryHeap).headed"
    else if drops && natAbs then
      s!"ContractLayer.extend (NatAbs.extend (IntArithRun.extend ({base}) \
        ({ghost} entry entryHeap).headed) ({ghost} entry entryHeap).headed) \
        ({ghost} entry entryHeap).headed"
    else if drops && (natArith || intArith) then
      s!"ContractLayer.extend ({layer}.extend \
        ({base}) ({ghost} entry entryHeap).headed) ({ghost} entry entryHeap).headed"
    else if drops then
      s!"ContractLayer.extend ({base}) ({ghost} entry entryHeap).headed"
    else s!"EndToEnd.{ContractHeader.runtimeText header natArith intArith} {ns ++ `program} \
      entry entryHeap"
  let reading := if drops && (natArith || intArith || natAbs) then
      "The ghost reads the blocks of the entry world from the entry heap and every other block as \
        a `malloc` object with the big-number header (`MpzGhost.withMalloc`)."
    else
      "The ghost's word reading is a satisfiability model of the contracts, not the runtime MPZ \
        layout (`MpzGhost.withWord`)."
  let big := if fields then
      ", entered with arguments that are, at the parameters of a depth in the lists of the \
        claim, big numbers in the caller state at depth 0 and constructor objects whose heap \
        fields have the depth one less at the other depths (`deepSetsArguments`),"
    else if drops && marked then
      ", entered with arguments that are big numbers in the caller state at the parameters that \
        it drops or passes to a call at a position of the marking `closingMarks` \
        (`countedBigArgumentsAt`),"
    else if drops then
      ", entered with arguments that are big numbers in the caller state at the parameters that \
        it drops or passes to a call of the module (`countedBigArguments`),"
    else ""
  let cellsOf := if once then s!" and the once cells `{ns ++ `cells}`" else ""
  let table := if natCalls then
      " with the calls of the table of the exported `Nat` runtime functions \
        (`Source.Model.prims.withNatCalls`)"
    else ""
  let cells := if tables then s!", at every map `value` of the closed terms that the bodies read \
      to source values of the IR types of their once cells (`GeneratedValueType`), from the \
      caller worlds where the ground statics `{ns ++ `module_statics}`{cellsOf} are placed and \
      warm with the values `value` (`Closing.TablesWarm`)"
    else if once then s!", at every map `value` of the closed terms that the bodies read \
      to source values of the IR types of their once cells `{ns ++ `cells}` \
      (`GeneratedValueType`), from the caller worlds where those cells are warm with the values \
      `value` (`OnceStatics.Warm`)" else ""
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with the calls of the \
    module of `{f}` and its callees closed under the contracts (`EndToEnd.{claim}`, an instance \
    of `EndToEnd.{over}`, level 1 under the contract scope{nat}){cells}: for every entry \
    world `entry` and entry heap `entryHeap`, every terminating run of the body in the model of \
    the top-half primitives{table} whose calls of a member run its body{big} is a \
    `{if tables && drops then "ClightCallRunAtWarm" else "ClightCallRunAt"} ({tied})` of the \
    function in `clightModel {ns ++ `program} ({runtime})`: a \
    `ClightCallRun` from every caller world that extends `entry` and whose memory the ghost ties \
    to the source heap of the caller (`MpzTied`){counts} to such a world. {reading}"

/-- The documentation of the claim of the route from the initial memory of the program
(`EndToEnd.ContractTablesValueInitialRuns`), for the declaration `declaration` of `f` in the
namespace `ns`, at the ground statics `f.certified.module_statics` and no once cell. -/
def initialDoc (ns f declaration : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with the calls of the \
    module of `{f}` and its callees closed under the contracts, over the ground statics \
    `{ns ++ `module_statics}`, from the initial memory of the program and the initial source \
    state with the object of every static (`EndToEnd.ContractTablesValueInitialRuns`, level 1 \
    under the contract scope): the program has an initial memory in which, for some source \
    address of each static and some world at the frontier of that memory that avoids the pointer \
    globals of the statics, the statics are placed (`GroundStatics.Placed`), their pointer \
    globals are valid blocks, and the source state `GroundStatics.initialSourceOf` of the \
    objects of the statics is in `AllocationStateRelation` with it; at the address of each \
    static that state holds the ground string object of the string that the declaration of the \
    static in `{ns ++ `record}` denotes (`EndToEnd.stringLiteral?`), whose block holds the bytes \
    of a ground string object with that string in that memory and at the end of every Clight run \
    from it (`EndToEnd.RunsKeepBytes`), or the constructor object of the constructor literal \
    that the declaration denotes (`EndToEnd.constructorLiteral?`); every source address below the \
    frontier is the address of a static; and from that world, that memory and that source state \
    (`EndToEnd.ContractTablesCallRefinesFrom`), at the ghost `MpzGhost.withWord` of that world \
    and the heap of that state, every terminating run of the body in the model of the top-half \
    primitives whose calls of the statics read their objects and whose calls of a member run its \
    body, entered with arguments of the parameter types, is a run of the call of the function \
    in `clightModel {ns ++ `program}` at the contract runtime of that ghost, whose result has the \
    generated type of the declaration's result type. The ghost's word reading is a \
    satisfiability model of the contracts, not the runtime MPZ layout (`MpzGhost.withWord`)."

/-- The documentation of the claim `EndToEnd.CountedContractArrayModuleCallRefines` of the route
at the reads of the `Array` table for the declaration `declaration` of `f` in the namespace `ns`,
and of `EndToEnd.HeaderCountedContractArrayModuleCallRefines` at the inline-closure header
(`header`). -/
def arrayRefinesDoc (header : Bool) (ns f declaration : Name) : String :=
  let claim := if header then "HeaderCountedContractArrayModuleCallRefines"
    else "CountedContractArrayModuleCallRefines"
  let runtime := if header then "headerContractArrayRuntime" else "contractArrayRuntime"

  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with the calls of the \
    module of `{f}` and its callees closed under the contracts at the source model with the \
    `Array` calls (`EndToEnd.{claim}`, an instance of \
    `EndToEnd.CountedContractArrayModuleCallRefinesOver`, level 1 under the contract scope, the \
    contracts of the Nat arithmetic of `lean.h` and those of the `Array` table): for every entry \
    world `entry` and entry heap `entryHeap`, every terminating run of the body at the source \
    model with the `Array` calls whose calls of a member run its body, entered with arguments \
    that are big numbers in the caller state at the parameters that it drops or passes to a call \
    of the module (`countedBigArguments`), is a `ClightCallRunAt` of the function in \
    `clightModel {ns ++ `program} (EndToEnd.{runtime} {ns ++ `program} \
    (MpzGhost.withMalloc entry entryHeap).headed)` under the counts of the caller's objects \
    (`WithCounts 0`), the tie of the ghost (`MpzTied`) and the read tie of the array and string \
    objects (`ArrayCall.ReadTie` at `ArrayCall.StringsDefined`). The ghost reads the blocks of the \
    entry world from the entry heap and every other block as a `malloc` object with the \
    big-number header (`MpzGhost.withMalloc`). The definitions of the program at the C names of \
    the operations are the externals of the table (`ArrayCallees.Externals`, by kernel \
    reduction), and the program defines the C function of no operation of the table other than \
    the reads (`ArrayCall.keptOp`, by kernel reduction of `ArrayCall.definesOps`)."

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
`EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines`. With the `Int` arithmetic of
`lean.h` (`intArith`, with drops at the LP64 header) the runtime
`ContractLayer.extend (IntArithRun.extend (EndToEnd.dispatcher programE) ghost) ghost` and the
profile `BodyProfile.intArithAt programE globalsE ghost` at
`ghost = (MpzGhost.withMalloc entry entryHeap).headed`, those of
`EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines`. With both
(`natArith && intArith`, at the LP64 header) the runtime `ContractLayer.extend (NatArithRun.extend
(IntArithRun.extend (EndToEnd.dispatcher programE) ghost) ghost) ghost` and the profile
`BodyProfile.natIntArithAt programE globalsE ghost` at the same ghost, those of
`EndToEnd.CountedDropsNatIntArithTablesModuleCallRefines`. At the reads of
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
  let baseE ← if natAbs && natArith then
      mkAppM ``CertiLean.Tactic.Header.NatArithRun.extend #[natAbsE, ghostE]
    else if natAbs then pure natAbsE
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
      pure (mkApp4 (mkConst ``BodyProfile.natCallAt) programE globalsE ghostE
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

/-- The once reads of closed terms of the bodies of the members `members` of a module in the
evaluation `evaluation` of the recording `recording`: the first read of each closed term over the
bodies in order (`Once.onceReadsWithin`). -/
def moduleReads (recording : Recording) (evaluation : Evaluation) (members : List Nat) :
    List Once.Read :=
  (members.filterMap fun i => match evaluation.definitions[i]? with
    | some definition => match definition.declaration.value with
      | .code code => some (Once.onceReadsWithin recording evaluation.functions code)
      | .extern _ => none
    | none => none).flatten.foldl
    (fun reads read => if reads.any (·.name == read.name) then reads else reads ++ [read]) []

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

/--
The contract module route for `f` (see the module docstring), with the inline-closure header if
`header`, the header nodes `headers` of the module (`Calls.lineHeaders`) and their links `linksE`
with the proof `linkedE` of `∀ link ∈ links, Header.ExternLink link.1 link.2`, and the once
reads `reads` of the bodies (`moduleReads`), which the route takes with the `Int` arithmetic of
`lean.h`, with its Nat arithmetic, and without them and without count steps, at the LP64 header
with the ground statics that the bodies read (`Statics.staticReads`) too, as with count
steps and drops at `dropsTables`.
It adds the inputs, readiness theorems and `CalleeBodyReady` theorems of the members and
`f.certified.refines` (with `f.certified.counted` at the claims of `DropsInitialClaim.initialHeads`
when every parameter of `f` has a scalar type), and returns the names of the theorems with the
kernel's heartbeats. It throws
when a member is not of the line route or when the body validator certifies a member's body on
neither the witness without node checks nor the witness with them. With the hook
`arrayExternals?`, which builds the proof of `ArrayCallees.Externals` of the program from the proof
that its definition names are distinct, it takes a module with count steps whose bodies call an
operation of the `Array` table (see the module docstring). The table of the ground statics is
closed under the fields of their constructor statics at the declarations `recorded`
(`Statics.closeReads`).
-/
def certifyWithRoots (memberRoots : List Name) (hooks : Module.Hooks) (context : Module.Context)
    (header : Bool) (headers : List Calls.HeaderNode) (linksE linkedE : Expr) (reads : List Once.Read)
    (arrayExternals? : Option (Expr → Expr → TermElabM Expr))
    (recorded : Array (Decl .impure)) (shapedOnce : Bool) :
    TermElabM (Array (Name × Nat)) := do
  let ns := certileanNamespace (← getEnv) context.f
  let inputType := mkConst ``Closing.Input
  let inputE := mkConst (ns ++ `input)
  let programE := mkConst (ns ++ `program)
  let bodies := context.members.filterMap fun i =>
    match context.evaluation.definitions[i]? with
    | some definition => match definition.declaration.value with
      | .code code => some code
      | .extern _ => none
    | none => none
  -- With count steps (`countSteps`).
  let counted := countSteps bodies
  -- With drops when a body fails `ContractLine.checkCounted [] []` (a decrement): the candidate
  -- passes `ContractLine.checkCountedWith true [] []` and `countedBigLetsModule` or
  -- `deepSetsModule` then.
  let drops := bodies.any fun body => !ContractLine.checkCounted [] [] body
  -- Whether a body calls `Int.ofNat`; with drops at the LP64 header the claim is the one with the
  -- Nat arithmetic, whose selection of kinds may be empty.
  let callsNatToInt := bodies.any fun body =>
    (Module.codeCalls body).any Calls.natToIntNames.contains
  -- Whether a body calls an operation of the table of the exported `Nat` runtime functions
  -- (`Source.Model.NatCallOp`); with drops at the LP64 header the claim is the one with the Nat
  -- arithmetic and the contracts of the table (`natCalls`).
  let natCallNames := Source.Model.NatCallOp.all.map Source.Model.NatCallOp.name
  let callsTable := bodies.any fun body => (Module.codeCalls body).any natCallNames.contains
  -- With count steps, the route takes no module whose bodies call `Int.ofNat` (a name of
  -- `Calls.natToIntNames`) but one with drops at the LP64 header, before it adds the members.
  if counted && (!drops || header) && callsNatToInt then
    throwError "counted: a body of the module has a nonpersistent increment or calls `Nat.mod`, \
      which the route takes only without `Int.ofNat` or with drops at the LP64 header"
  -- A module whose bodies call an operation of the `Array` table and not `Int.ofNat`, when the
  -- caller gives the hook `arrayExternals?`: the claim with the read tie and the Nat arithmetic
  -- (`countedContractArrayModuleCallRefinesOver_linked`, at either header), over the links of the
  -- header rows that the bodies call, which name no operation of the table (`unlinked`, by
  -- `Closing.Input.notLinked_of_all` and the kernel's reduction of `List.all`). Its bodies are
  -- certified with count steps and drops, also those of a module without them: the theorem holds
  -- at every value of `drops`, and a body without count steps passes the node checks with them.
  let array := !callsNatToInt && arrayExternals?.isSome && bodies.any ArrayHeader.callsArray
  -- With count steps and without drops, a module whose bodies read closed terms through once
  -- cells and call no function of `Int` other than its comparisons of the contract registry
  -- (`callsIntOther`), no `Int.ofNat`, no `Int` arithmetic and no Nat arithmetic of `lean.h`
  -- (`cellsCounted`): the route of the tables with drops (`dropsTables`), whose theorem holds at
  -- every value of `drops`. At the LP64 header and without the `Array` table, the same with the
  -- `Int` arithmetic of `lean.h` when a body calls a comparison of the contract registry
  -- (`callsComparison`): the route of both tables with both arithmetics (`natIntTables`).
  -- With the calls of `Int.natAbs` (a name of `Calls.natAbsNames`) at the LP64 header, also
  -- without count steps: the same route with `lean_nat_abs` (`natAbsTables`).
  let natAbs := !header && bodies.any fun body =>
    (Module.codeCalls body).any Calls.natAbsNames.contains
  let cellsCounted := (counted || natAbs) && !drops && !callsNatToInt &&
    !bodies.any (callsIntOther · (if natAbs then Calls.natAbsNames else [])) &&
    (!(EmitC.IntArithClight.Kind.all.any fun kind => bodies.any (Calls.callsIntArith kind)) ||
      counted && !natAbs && !header && !array && bodies.any callsComparison) &&
    !(EmitC.NatArithClight.Kind.all.any fun kind => bodies.any (Calls.callsNatArith kind)) &&
    bodies.any fun body => !(Once.codeReads context.evaluation.functions body).isEmpty
  -- Without count steps and drops, a module whose bodies read closed terms through once cells and
  -- call a remainder of the `Int` arithmetic of `lean.h` (`callsIntRemainder`, whose calls the
  -- route takes only with drops, at their program facts `IntArithRun.SliceCore`), and no Nat
  -- arithmetic, `Int.ofNat` or other function of `Int` (`callsIntOther`)
  -- (`remainderCells`): the route of both tables with drops and the `Int` arithmetic
  -- (`dropsTables`), whose theorem holds at every value of `drops` and of `counted`.
  let remainderCells := !counted && !drops && !callsNatToInt &&
    !bodies.any (callsIntOther ·) && bodies.any callsIntRemainder &&
    !(EmitC.NatArithClight.Kind.all.any fun kind => bodies.any (Calls.callsNatArith kind)) &&
    bodies.any fun body => !(Once.codeReads context.evaluation.functions body).isEmpty
  let drops := drops || array || cellsCounted || remainderCells
  let counted := counted || cellsCounted || remainderCells || array
  let (callees, calleeCosts) ← Module.addMembersWithRoots memberRoots hooks context header
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Module.Member :=
    #[{ name := context.f, input := inputE, ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  let first := members[0]!
  let membersE ← mkListLit inputType (members.toList.map (·.input))
  let declarationsE ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersE]
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) declarationsE
  let primitivesE := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``CertiLean.Source.Model.prims) globalsE
  let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none, certificateE]
  -- The kinds of the Nat arithmetic of `lean.h` that the bodies of the module call, with their
  -- lowered functions and slices (`Calls.natArithNode?`).
  let natArithNodes ← (EmitC.NatArithClight.Kind.all.filter fun kind =>
      bodies.any (Calls.callsNatArith kind)).filterMapM fun kind =>
    Calls.natArithNode? context.evaluation inputE namesNodupE header kind
  -- Whether a body calls a kind of the `Int` arithmetic of `lean.h`; with drops at the LP64
  -- header, `Int.ofNat` then goes with the `Int` claim.
  let callsIntKinds := EmitC.IntArithClight.Kind.all.any fun kind =>
    bodies.any (Calls.callsIntArith kind)
  let natArith := !natArithNodes.isEmpty ||
    (drops && !header && ((callsNatToInt && !callsIntKinds) || callsTable)) || array
  -- With drops, a module whose `let`s fail `countedBigLetsModule` and that passes
  -- `deepSetsModule` at the lists `sets` of `deepSetsOf` and at `bigResultNames` (projected
  -- parameter fields): the claims of `deepSetsModuleCallRefinesOver_linked`, at the arguments of
  -- the drops claim, and with the Nat arithmetic those of
  -- `deepSetsNatArithModuleCallRefinesOver_linked`, at the arguments of `baseArgs`; the claim
  -- and the theorem take `sets` as a literal.
  let declarations := context.members.filterMap fun i =>
    (context.evaluation.definitions[i]?).map (·.declaration)
  -- Whether every parameter of `f`, the first member, has a scalar type (`DropsInitialClaim.add`).
  let scalar := (context.members.head?.bind (context.evaluation.definitions[·]?)).any
    fun definition => scalarParameters definition.declaration.params.toList
  let bigNames := bigResultNames declarations
  let sets := deepSetsOf declarations bigNames
  -- With drops, count steps and the `Int` arithmetic of `lean.h` (without the Nat arithmetic,
  -- `Int.natAbs`, `Int.ofNat` and the calls of the table), a module that reads ground statics or
  -- closed terms (`warmReads`), whose `let`s fail `warmBigLetsModule` at those reads and, but at
  -- the inline-closure header, `countedBigLetsModule`, and pass `markedWarmModule` at the marking
  -- `marksOf (closingMarks P)` and the names `markedNames` (`marked`): both tables at that
  -- marking (`dropsTables`), not the projected parameter fields. Only the arguments at the marked
  -- positions are then big numbers: a member may take a structure whose fields it reads and pass
  -- the result of a call of a member of `markedNames` to a decrement.
  -- The ground statics that the bodies read (`Statics.staticReads`), other than the members: at
  -- the LP64 header without count steps, drops and the arithmetic of `lean.h`, the route reads
  -- them with the once reads (`tables`): the table `f.certified.module_statics`, the function map
  -- `Closing.Input.contractModuleTableFunctions` and the claim `ContractTablesModuleCallRefines`.
  -- The table is closed under the fields of the constructor statics (`Statics.closeReads`).
  let statics := (Statics.closeReads context.evaluation.functions recorded (bodies.foldl
      (fun found code => Statics.staticReads context.evaluation.functions code found) #[])).filter
    fun entry => !members.any (·.name == entry.1)
  let warmReads := statics.toList.map (·.1) ++ reads.map (·.name)
  let markEntries := closingMarks declarations
  let markedNamesList := markedNames declarations warmReads (marksOf markEntries)
  let marked := !array && drops && counted && callsIntKinds && !natArith && !natAbs &&
    !callsNatToInt && !callsTable && !warmReads.isEmpty &&
    (header || !countedBigLetsModule declarations bigNames) &&
    !warmBigLetsModule declarations warmReads &&
    markedWarmModule declarations warmReads markedNamesList (marksOf markEntries)
  -- The measured object-tag callers use the same counted claim, with typed tagged boxes.
  let objectTags := header && counted && drops && !array && !natArith && !callsIntKinds &&
    !callsTable && !callsNatToInt && !natAbs && !marked && warmReads.isEmpty &&
    countedBigLetsModuleWithBoxes declarations bigNames &&
    bodies.any fun body => (Module.codeCalls body).contains ``getObjTagNat
  let fields := !objectTags && !array && drops &&
    !countedBigLetsModule declarations bigNames &&
    deepSetsModule declarations sets bigNames && !marked
  -- With drops at the LP64 header without projected fields, the calls of the table: the runtime
  -- `NatExternal.extend`, the profile `BodyProfile.natCallAt` and the claim of
  -- `countedDropsNatCallModuleCallRefines_linked`.
  let natCalls := callsTable && drops && !header && !fields && !array
  -- With drops and the Nat arithmetic at the LP64 header, the definition of `f` alone with self
  -- calls in tail position (`tailAlone`): the function map `Closing.Input.contractCellFunctions`
  -- with no function at its name and no call target for it, so that the search leaves a `hole` at
  -- each self call, which `BodyProfile.checkSelfTails` certifies at `tails = true`, and the claim
  -- of `Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`, with the
  -- deep sets (`fields`) the claim of
  -- `Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked`.
  let tails := drops && natArith && !header && !natCalls && !array &&
    !callsNatToInt && (match context.members with
      | [index] => tailAlone context.evaluation index
      | _ => false)
  -- The same at a module of several definitions, one of whose bodies makes self calls in tail
  -- position (`SelfTail.tailCalls`): over the function map of the module, which maps each
  -- member's name to its function, every member is certified at `tails = true` (`selfTails`),
  -- the holes of its witness being its self calls in tail position
  -- (`BodyProfile.checkSelfTails`), and the claim is
  -- `Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked`, with the
  -- deep sets (`fields`)
  -- `Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked`, with the
  -- calls of the table (`natCalls`)
  -- `Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked`, also at a
  -- module of one definition (which `tails` does not take with the calls of the table), and at the
  -- reads of the `Array` table (`array`, at either header, also at a module of one definition)
  -- `Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked` at
  -- `tails = true`.
  let tailMembers := drops && natArith && (!header || array) && !callsNatToInt &&
    (context.members.length > 1 || natCalls || array) &&
    context.members.any (SelfTail.tailCalls context.evaluation)
  let selfTails := tails || tailMembers
  -- At the reads of the `Array` table: every body passes `immediateBigLets` at the locals that it
  -- drops or passes to a call of the module, and the program defines the C function of no
  -- operation of the table other than the reads (`ArrayCall.keptOp`), by the kernel's reduction
  -- of `ArrayCall.definesOps`.
  if array then
    let immediate := declarations.all fun declaration => match declaration.value with
      | .code code => immediateBigLets declarations
        (countedDecIds code ++ countedCallIds declarations code) code
      | .extern _ => true
    unless immediate do
      throwError "array: a `let` of a body of the module that the body drops calls an operation \
        of the `Array` table whose result can be a heap address (`immediateBigLets`)"
    let changesE := mkApp2 (mkConst ``Tactic.Certify.ArrayCall.definesOps)
      (mkLambda `op .default (mkConst ``Source.Model.ArrayOp)
        (mkApp (mkConst ``Bool.not) (mkApp (mkConst ``Tactic.Certify.ArrayCall.keptOp) (.bvar 0))))
      programE
    unless ← Body.kernelTrue (mkApp (mkConst ``Bool.not) changesE) do
      throwError "array: the program defines the C function of an operation of the `Array` table \
        other than the reads (`ArrayCall.keptOp`)"
  -- The proof that the definition names of the program of a member are distinct, at the reads of
  -- the `Array` table (`memberRuntimeProfile`).
  let arrayNodup? (input : Expr) : MetaM (Option Expr) := do
    unless array do return none
    some <$> mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) input]
  let (natSelectedE, natSlicedE) ← Calls.natArithSelection inputE natArithNodes
  -- The kinds of the `Int` arithmetic of `lean.h` whose calls build their results (with drops the
  -- remainders too, at their program facts `IntArithRun.SliceCore`) and that the bodies call,
  -- with their lowered functions and slices (`Calls.intArithNode?`), at the LP64 header without
  -- count steps and without the Nat arithmetic: the claim has the contracts of one family
  -- (`IntArithModuleCallRefines`, with drops `CountedDropsIntArithModuleCallRefines`).
  let intArithNodes ← if (header && !(drops && counted)) || (counted && !drops) || natArith || fields
    then pure [] else
    (EmitC.IntArithClight.Kind.all.filter fun kind =>
      (kind.builds || drops) && bodies.any (Calls.callsIntArith kind)).filterMapM fun kind =>
    Calls.intArithNode? context.evaluation inputE namesNodupE header kind
  let intArith := !intArithNodes.isEmpty
  -- With count steps and drops at the LP64 header, without projected fields, the `Array` table,
  -- the calls of the table and self tail calls, without the `Int` arithmetic of `lean.h` beside
  -- the calls of `Int.natAbs`, and with `Int.ofNat` only with the Nat or the `Int` arithmetic, a
  -- module that reads ground statics or closed terms takes both tables too (`dropsTables`): the
  -- claim `CountedDropsTablesModuleCallRefines`, with the Nat arithmetic
  -- `CountedDropsNatArithTablesModuleCallRefines`, with the `Int` arithmetic
  -- `CountedDropsIntArithTablesModuleCallRefines`, whose `let`s pass `warmBigLetsModule` at the
  -- names of the tables. At the inline-closure header only with the `Int` arithmetic and `let`s
  -- that pass `warmBigLetsModule`: `HeaderCountedDropsIntArithTablesModuleCallRefines`.
  let dropsTables := drops && counted && (!header || intArith) && !(intArith && natAbs) &&
    !fields && !array && !natCalls && !selfTails && (natArith || intArith || !callsNatToInt) &&
    (!statics.isEmpty || !reads.isEmpty) &&
    (!header || marked ||
      warmBigLetsModule declarations (statics.toList.map (·.1) ++ reads.map (·.name)))
  -- With the Nat and the `Int` arithmetic of `lean.h` at the LP64 header, without `Int.natAbs`,
  -- both tables also when they are empty: the claim `CountedDropsNatIntArithTablesModuleCallRefines`
  -- is the only claim with both arithmetics (`natIntTables`). A module of `cellsCounted` with the
  -- `Int` arithmetic (so with a comparison of the contract registry, whose call runs only under
  -- the memory-reading invariant of the Nat arithmetic) takes it too, at the empty selection of
  -- the Nat arithmetic, and then counts as a module with the Nat arithmetic; a module with drops of
  -- its own keeps the route of the `Int` arithmetic with drops.
  let natIntTables := drops && counted && !header && (natArith || cellsCounted) && callsIntKinds &&
    !natAbs && !fields && !array && !natCalls && !selfTails && !marked &&
    warmBigLetsModule declarations (statics.toList.map (·.1) ++ reads.map (·.name))
  let natArith := natArith || natIntTables
  let dropsTables := dropsTables || natIntTables
  -- At the inline-closure header the `Int` arithmetic goes only with both tables
  -- (`HeaderCountedDropsIntArithTablesModuleCallRefines`); without them the module takes the
  -- route it takes without the `Int` arithmetic.
  let intArithNodes := if header && !dropsTables then [] else intArithNodes
  -- With the Nat arithmetic at both tables, without the calls of `Int.natAbs`, the kinds of the
  -- `Int` arithmetic that the bodies call as well (`natArith && intArith`): the runtime
  -- `NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost`, the profile
  -- `BodyProfile.natIntArithAt`, the function map `Closing.Input.contractModuleTableFunctionsNatInt`
  -- and the claim `CountedDropsNatIntArithTablesModuleCallRefines`.
  let intArithNodes ← if natIntTables then
      (EmitC.IntArithClight.Kind.all.filter fun kind =>
        bodies.any (Calls.callsIntArith kind)).filterMapM fun kind =>
      Calls.intArithNode? context.evaluation inputE namesNodupE header kind
    else pure intArithNodes
  let intArith := !intArithNodes.isEmpty
  -- The marked route (`marked`) at both tables with the `Int` arithmetic (`markedTables`): the
  -- claim of `countedMarkedIntArithTablesModuleCallRefines_linked` at the names, the marking and
  -- `markedWarmModule` at the names of the tables, decided by the kernel.
  let markedTables := marked && dropsTables && intArith
  let (arithSelectedE, arithSlicedE) ← Calls.intArithSelection inputE intArithNodes (core := drops)
  -- At once reads with the `Int` or the Nat arithmetic, or without them and without count steps
  -- (at either header): the table `f.certified.cells` of the reads. With drops the route reads no
  -- closed term but at `dropsTables`.
  -- Whether the module reads closed terms with count steps, which the route then drops below.
  let countedReads := counted && !reads.isEmpty
  let reads :=
    if ((intArith || natArith || !counted) && !drops) || dropsTables then reads
    else []
  let tables :=
    (!header && !counted && !natArith && !intArith && !drops && !statics.isEmpty) || dropsTables
  if dropsTables && !markedTables && !warmBigLetsModule declarations
      (statics.toList.map (·.1) ++ reads.map (·.name)) then
    throwError "drops: a `let` whose local a body drops or passes to a call of the module calls a \
      ground static or a closed term that the body reads (`warmBigLetsModule`)"
  -- With the shaped validator (`shapedOnce`) the route of once reads, also at the empty table.
  let once := (!reads.isEmpty || shapedOnce) && !tables
  let noPointers ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []
  let staticsName := ns ++ `module_statics
  let staticsE ← if tables then do
      let staticsValue ← Statics.staticsExpr statics
      hooks.addDefinition staticsName (← inferType staticsValue) staticsValue
        s!"The ground statics that the bodies of the module of `{context.f}` read, \
          {Once.namesText (statics.toList.map (·.1))}: for each, its name and the LP64 \
          identifier of its static (`StaticValues`)."
      pure (mkConst staticsName)
    else pure noPointers
  let cellsE ← if !reads.isEmpty then do
      let cellsName := ns ++ `cells
      let cellsE ← Once.cellsE reads
      hooks.addDefinition cellsName (← inferType cellsE) cellsE
        s!"The once cells that the bodies of the module of `{context.f}` read, of the closed terms \
          {Once.namesText (reads.map (·.name))}: for each, its name, its IR type and the LP64 \
          identifiers of its slot `c` and its cell `c_once` (`OnceTarget.entry` of its once \
          target, `Closing.Input.onceTarget`)."
      pure (mkConst cellsName)
    else mkListLit Once.cellType []
  -- Without count steps no selected kind is `.mod`: the premise `noMod` by `decide`.
  let noModE ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
    #[natSelectedE, mkConst ``CertiLean.EmitC.NatArithClight.Kind.mod]))
  -- `lean_nat_to_int` when a body of the module calls `Int.ofNat` (`Calls.natToIntNode?`).
  let natToInt? ← if callsNatToInt then
      Calls.natToIntNode? context.evaluation inputE programE namesNodupE header
    else pure none
  let (nodes, ofNatNodes, ofIntNodes, selectionE, slicedE, intSelectedE, intSlicedE) ←
    selection context.evaluation inputE programE namesNodupE header (natArith || intArith) natToInt?
  -- With the calls of `Int.natAbs` at `dropsTables` (`natAbsTables`):
  -- the lowered `lean_nat_abs` with its program facts (`Calls.natAbsNode?`, at the slices of the
  -- comparisons of the selection, the third argument of `Closing.ContractSelection.Slices.mk`),
  -- the function map `Closing.Input.contractModuleTableFunctionsNatAbs`, its call targets, the
  -- runtime with the contracts of `Contract.NatAbs.family` and the claim
  -- `CountedDropsNatAbsTablesModuleCallRefines`; with the Nat arithmetic the function map
  -- `Closing.Input.contractModuleTableFunctionsNatNatAbs` and the claim
  -- `CountedDropsNatArithNatAbsTablesModuleCallRefines`.
  let natAbsNode? ← if natAbs && dropsTables && !callsNatToInt then
      Calls.natAbsNode? context.evaluation inputE namesNodupE header nodes slicedE.getAppArgs[2]!
    else pure none
  if natAbs && dropsTables && !callsNatToInt && natAbsNode?.isNone then
    throwError "natAbs: the lowered unit has no `lean_nat_abs` with the program facts of \
      `NatAbs.Targets` at the LP64 header (`Calls.natAbsNode?`)"
  let natAbsTables := natAbsNode?.isSome
  let functionsE := if tails then
      mkAppN (mkConst ``Closing.Input.contractCellFunctions)
        #[inputE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE,
          mkApp (mkConst ``CertiLean.Tactic.Header.NatArithRun.selectedFunctions) natSelectedE,
          cellsE]
    else if tables && natArith && natAbsTables then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatNatAbs)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          mkConst ``Contract.NatAbs.lp64Identifiers, staticsE, cellsE]
    else if tables && natArith && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          arithSelectedE, staticsE, cellsE]
    else if tables && natArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNat)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          staticsE, cellsE]
    else if tables && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE,
          staticsE, cellsE]
    else if tables && natAbsTables then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctionsNatAbs)
        #[inputE, membersE, linksE, selectionE, Calls.natToIntIdsE,
          mkConst ``Contract.NatAbs.lp64Identifiers, staticsE, cellsE]
    else if tables then
      mkAppN (mkConst ``Closing.Input.contractModuleTableFunctions)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, staticsE,
          cellsE]
    else if once && natArith then
      mkAppN (mkConst ``Closing.Input.contractModuleCellFunctionsNat)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE,
          cellsE]
    else if once && intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleCellFunctionsInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE,
          cellsE]
    else if once then
      mkAppN (mkConst ``Closing.Input.contractModuleCellFunctions)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, cellsE]
    else if intArith then
      mkAppN (mkConst ``Closing.Input.contractModuleFunctionsInt)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, arithSelectedE]
    else if natArith then
      mkAppN (mkConst ``Closing.Input.contractModuleFunctionsNat)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE]
    else mkAppN (mkConst ``Closing.Input.contractModuleFunctions)
      #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE]
  -- The call table over a program: one target per member, then the header targets, then the
  -- targets of the comparisons and of the `ofNat` and `ofInt` functions.
  -- With self calls in tail position (`tails`) no member target.
  let memberTargetsOf ← if tails then pure fun _ => [] else
    Module.memberTargets members functionsE namesNodupE
  -- The targets other than the members' over a program and a function map.
  let otherTargets (program functions : Expr) : List Expr :=
    headers.map (·.target program functions namesNodupE) ++
      nodes.flatMap (·.targets program functions namesNodupE) ++
      ofNatNodes.flatMap (·.targets program functions namesNodupE) ++
      ofIntNodes.flatMap (·.targets program functions namesNodupE) ++
      natArithNodes.flatMap (·.targets program functions namesNodupE) ++
      intArithNodes.flatMap (·.targets program functions namesNodupE) ++
      natToInt?.toList.flatMap (·.targets program functions namesNodupE) ++
      natAbsNode?.toList.flatMap (·.targets program functions namesNodupE)
  let targets (program : Expr) : List Expr :=
    memberTargetsOf program ++ otherTargets program functionsE
  let targetNames := (if tails then #[] else members.map (fun member => some member.name)) ++
    (headers.map fun header => some header.row.function).toArray ++
    (nodes.flatMap fun node => node.names.map some).toArray ++
    (ofNatNodes.flatMap fun node => node.names.map some).toArray ++
    (ofIntNodes.flatMap fun node => node.names.map some).toArray ++
    (natArithNodes.flatMap fun node => (Calls.natArithNames node.kind).map some).toArray ++
    (intArithNodes.flatMap fun node => (Calls.intArithNames node.kind).map some).toArray ++
    (natToInt?.toList.flatMap fun _ => Calls.natToIntNames.map some).toArray ++
    (natAbsNode?.toList.flatMap fun _ => Calls.natAbsNames.map some).toArray
  -- The names of the targets other than the members'.
  let otherNames := targetNames.extract (if tails then 0 else members.size) targetNames.size
  let blockAllocation := mkConst ``BlockAllocation
  let heapType := mkConst ``CertiLean.Runtime.Heap
  let onceNames := (reads.map (·.name)).toArray
  -- With members that have an object `cases` on a parameter at once reads, or at none, at the
  -- inline-closure header (`shapedOnce`): the signature of their shapes (`Module.addSignature`),
  -- and every member certified by the counted shaped validator (`ContractOnceShaped`).
  -- With count steps and no once reads: the members with self tail calls that call no other
  -- member (`ContractOnceShaped.tailLeaves`, at the targets other than the members), each
  -- certified alone; the route needs one.
  let shapedFlags := shapedOnce && header && once && !drops && !natArith && !intArith &&
    !fields && !array && !selfTails
  let leaves ← if shapedFlags && counted && !countedReads then
      ContractOnceShaped.tailLeaves declarations otherNames
    else pure []
  let shapedOnce := shapedFlags && (!counted || !leaves.isEmpty)
  let shaped ← if shapedOnce then
      pure ((← ContractOnceShaped.members declarations targetNames onceNames leaves) ++ leaves)
    else pure []
  let alone (name : Name) : Bool := leaves.any (·.declaration.name == name)
  if shapedOnce && shaped.isEmpty then
    throwError "no member of the module of {context.f} has an object `cases` on a parameter \
      that the shaped validator takes (`Shaped.memberShape?`); members with an increment or a \
      decrement that is not persistent: {ContractOnceShaped.countedNames declarations}"
  -- The members that pass a parameter to a shaped member claim it too (`claimMembers`).
  let claims ← if shapedOnce then ContractOnceShaped.claimMembers declarations shaped
    else pure []
  if shapedOnce then
    if let some (caller, callee, localId) :=
        ContractOnceShaped.unclaimedCall? declarations (shaped ++ claims) then
      throwError "the call of {callee} in the body of {caller} passes the local \
        {localId.name} at a parameter whose shape the signature of the module claims, and the \
        shape context of {caller} claims no shape for that local, so the shape checker \
        (`checkModule`) rejects the call (`argumentsFit`)"
  let signatureE? ← if shapedOnce then
      some <$> Module.addSignature hooks context.f (shaped ++ claims)
    else pure none
  -- `CalleeBodyReady` of each member at every entry world and entry heap.
  for member in members do
    if let some signatureE := signatureE? then
      let programM := mkApp (mkConst ``Closing.Input.program) member.input
      let codeM := mkApp (mkConst ``Closing.Input.code) member.input
      -- A leaf with self tail calls: alone, at the table without its own name.
      let leaf := alone member.name
      let declarationM := mkApp (mkConst ``Closing.Input.declaration) member.input
      let memberFunctionsE ← if leaf then
          mkAppM ``EndToEnd.functionsWithout
            #[← mkAppM ``Signature.name #[← mkAppM ``Decl.toSignature #[declarationM]], functionsE]
        else pure functionsE
      let memberP ← if leaf then
          mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) [declarationM]
        else pure declarationsE
      let targetsM ← mkListLit (mkApp2 (mkConst ``CallTarget) programM memberFunctionsE)
        (if leaf then otherTargets programM memberFunctionsE else targets programM)
      let moduleE := mkApp5 (mkConst ``BodyModule.mk) programM memberFunctionsE targetsM staticsE
        (← mkListLit (mkApp (mkConst ``OnceTarget) programM)
          (← reads.mapM fun read => Once.targetE member.input read))
      let some declaration := declarations.find? (·.name == member.name)
        | throwError "no declaration of the member {member.name}"
      let .code code := declaration.value
        | throwError "the member {member.name} has no body"
      let parameters? := (shaped.find? (·.declaration.name == member.name)).map fun shapedMember =>
        shapedMember.parameter :: shapedMember.others.map (·.1)
      let shapesE := Module.memberShapesE signatureE member
      let (type, value, witness) ←
        withLocalDeclD `entry blockAllocation fun entry =>
        withLocalDeclD `entryHeap heapType fun entryHeap => do
          let (runtimeE, profileE) ← memberRuntimeProfile drops header member.input programM
            (if leaf then mkApp (mkConst ``GlobalInfo.ofDecls) memberP else globalsE) entry
            entryHeap natArith intArith
          let calleeE ← Module.generatedCalleeE true member.input member.ready programM runtimeE
          let search : Body.SearchContext :=
            { profile := profileE, module := moduleE, P := memberP, callee := calleeE,
              targetNames := if leaf then otherNames else targetNames, checkNodes := false,
              onceNames, counted := true }
          let some (witnessE, text) ←
              ContractOnceShaped.witness search member.name parameters? code codeM
            | throwError "the counted shaped search leaves holes in the body of the member \
                {member.name}"
          let inline := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
            (mkConst ``Bool.true)
          let layerE ← mkAppM ``Option.some #[mkAppN
            (mkConst ``Closing.Input.headerContractObjectTagLayer)
            #[member.input, inline, entry, entryHeap]]
          let validE ← mkAppM ``BodyModule.validateCountedShapedAtWith
            #[mkConst ``checkObjectCases, toExpr leaf, ContractOnceShaped.leafE,
              profileE, moduleE, layerE, shapesE, memberP, calleeE, witnessE, codeM]
          let (type, value) ← ContractOnceShaped.bodyReady
            (mkApp (mkConst ``Closing.Input.programCertificate) member.input) validE
          return (← mkForallFVars #[entry, entryHeap] type,
            ← mkLambdaFVars #[entry, entryHeap] value, text)
      let aloneText := s!", alone (the declaration list `[{member.name}]`, the table without \
        `{member.name}` (`EndToEnd.functionsWithout`), its self calls in tail position as holes)"
      let heartbeats ← hooks.addTheorem member.bodyReady type value
        s!"The body of the member `{member.name}` of the module of `{context.f}` passes at every \
          entry world and entry heap `BodyModule.validateCountedShapedAtWith checkObjectCases \
          {leaf}` with the leaf check `ContractLine.checkCounted [] []`, at the shape context of \
          its name in `{ns ++ `signature}`, on the witness {witness}, with the once reads of \
          `{ns ++ `cells}`{if leaf then aloneText else ""}."
      costs := costs.push (member.bodyReady, heartbeats)
      continue
    let programM := mkApp (mkConst ``Closing.Input.program) member.input
    let certificateM := mkApp (mkConst ``Closing.Input.programCertificate) member.input
    let codeM := mkApp (mkConst ``Closing.Input.code) member.input
    let targetType := mkApp2 (mkConst ``CallTarget) programM functionsE
    let targetsM ← mkListLit targetType (targets programM)
    -- At once reads, the once targets of the reads (`Once.targetE`), with the ground statics.
    let moduleE ← if once || tables then
        pure (mkApp5 (mkConst ``BodyModule.mk) programM functionsE targetsM staticsE
          (← mkListLit (mkApp (mkConst ``OnceTarget) programM)
            (← reads.mapM fun read => Once.targetE member.input read)))
      else pure (mkApp3 (mkConst ``BodyModule.ofTargets) programM functionsE targetsM)
    -- The inline-closure header has no filtered input (`Closing.Input.unfiltered_of_inline`).
    let filteredText ← if header then pure "" else
      pure (Module.profileDoc (← Module.inputFiltered member.input)
        (if array then "BodyProfile.contractArray"
          else if drops then
            (if natAbsTables && natArith then "BodyProfile.natArithNatAbsAt"
              else if natAbsTables then "BodyProfile.natAbsAt"
              else if natCalls then "BodyProfile.natCallAt"
              else if natArith && intArith then "BodyProfile.natIntArithAt"
              else if natArith then "BodyProfile.natArithAt"
              else if intArith then "BodyProfile.intArithAt" else "BodyProfile.contractWith")
          else if natArith then "BodyProfile.natArith"
          else if intArith then "BodyProfile.intArith" else "BodyProfile.contract"))
    let cellsText := if tables then s!" The body reads the ground statics of `{staticsName}`\
        {if reads.isEmpty then "" else s!" and the once cells of `{ns ++ `cells}`"} \
        (`CalleeBodyReadyWith` at those tables), over the function map \
        `Closing.Input.{if natArith && natAbsTables then "contractModuleTableFunctionsNatNatAbs"
          else if natArith && intArith then "contractModuleTableFunctionsNatInt"
          else if natArith then "contractModuleTableFunctionsNat"
          else if intArith then "contractModuleTableFunctionsInt"
          else if natAbsTables then "contractModuleTableFunctionsNatAbs"
          else "contractModuleTableFunctions"}`, which has no function at their names."
      else if once then s!" The body reads the once cells of `{ns ++ `cells}` through \
        their once targets (`CalleeBodyReadyWith` at that table), over the function map \
        `Closing.Input.{if natArith then "contractModuleCellFunctionsNat"
          else if intArith then "contractModuleCellFunctionsInt"
          else "contractModuleCellFunctions"}`, which has no function at their names."
      else ""
    -- The witness without node checks, else with them: the kernel's evaluation of the validator
    -- checks the nodes, so it may reject the first (as in `Module.memberShapedReady`). With the
    -- calls of the table only with them: the search yields their `arrayCall` nodes only then. With
    -- drops the node checks take the decrements of `BodyModule.validateAtWith` (`drops`).
    let mut heartbeats? : Option Nat := none
    -- At the reads of the `Array` table only the witness with node checks: its `arrayCall` nodes
    -- check the calls of the table (`BodyProfile.checkArrayCall`).
    for checkNodes in (if array || natCalls || objectTags then [true] else [false, true]) do
      let (type, value, witness) ←
        withLocalDeclD `entry blockAllocation fun entry =>
        withLocalDeclD `entryHeap heapType fun entryHeap => do
          -- At a filtered input, the profile at the header of its certificate
          -- (`ContractHeader.runtimeProfileOf`, `Module.profileAtInput`).
          let (runtimeE, profileE) ← memberRuntimeProfileWithObjectTags drops header member.input programM globalsE
            entry entryHeap natArith intArith natCalls
            (← arrayNodup? member.input) natAbsTables objectTags
          let calleeE ← Module.generatedCalleeE true member.input member.ready programM runtimeE
          let searchContext : Body.SearchContext :=
            { profile := profileE, module := moduleE, P := declarationsE, callee := calleeE,
              targetNames, checkNodes, onceNames, counted, drops }
          let (witness, holes) ← (Body.search searchContext codeM).run #[]
          -- With self calls in tail position the holes are those self calls
          -- (`BodyProfile.checkSelfTails`); in a module of several definitions a hole that is not
          -- one is the module route's rejection of the witness.
          let holesError : MetaM Unit := do
            let nodes := if checkNodes then
                " with node checks" ++ memberHolesText context.evaluation member.name witness
              else ""
            throwError "the witness {Body.witnessFormat witness} of the member {member.name} has \
              holes under the contract profile{nodes}"
          unless holes.isEmpty || selfTails do holesError
          let witnessE ← Body.witnessExpr witness
          let tailsChecked ← if selfTails then
              mkAppM ``BodyProfile.checkSelfTails #[profileE, calleeE, witnessE, codeM]
            else pure (mkConst ``Bool.true)
          if tailMembers then
            unless ← Body.kernelTrue tailsChecked do holesError
          if tails then
            unless ← Body.kernelTrue tailsChecked do
              throwError "a body under a hole of the witness {Body.witnessFormat witness} of the \
                member {member.name} is not a self call in tail position that the emitter writes \
                in place with the parameters assigned in order (`selfTailCheck`) or through \
                temporaries (`selfTailBufferedCheck`)"
          let valid ← if selfTails then
              mkAppM ``BodyModule.checkAtWith
                #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true,
                  mkConst ``Bool.true, witnessE, codeM]
            else if drops then
              mkAppM ``BodyModule.validateAtWith
                #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true,
                  mkConst ``Bool.true, witnessE, codeM]
            else if counted then
              mkAppM ``BodyModule.validateAt
                #[profileE, moduleE, declarationsE, calleeE, mkConst ``Bool.true, witnessE, codeM]
            else
              mkAppM ``BodyModule.validate
                #[profileE, moduleE, declarationsE, calleeE, witnessE, codeM]
          let idsE := (← inferType profileE).getAppArgs[2]!
          let identPair ← mkAppM ``Prod #[mkConst ``Clight.Ident, mkConst ``Clight.Ident]
          let noCells ← mkListLit (← mkAppM ``Prod
            #[mkConst ``Name, ← mkAppM ``Prod #[mkConst ``Lean.Expr, identPair]]) []
          let type ← if drops then
              mkAppM ``CalleeBodyReadyWith
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  calleeE, mkConst ``Bool.true, if tables then staticsE else noPointers,
                  if tables then cellsE else noCells, toExpr selfTails, mkConst ``Bool.true,
                  codeM]
            else if once || tables then
              mkAppM ``CalleeBodyReadyWith
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  calleeE, toExpr counted, staticsE, cellsE, mkConst ``Bool.false,
                  mkConst ``Bool.false, codeM]
            else if counted then
              mkAppM ``CalleeBodyReadyAt
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  calleeE, mkConst ``Bool.true, noPointers, codeM]
            else
              mkAppM ``CalleeBodyReady
                #[certificateM, programM, runtimeE, idsE, declarationsE, primitivesE, functionsE,
                  calleeE, codeM]
          let goal ← mkFreshExprMVar type
          let trueProof (check : Expr) : MetaM Expr := do
            mkExpectedTypeHint
              (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
              (← mkEq check (mkConst ``Bool.true))
          let proofs ← if selfTails then pure #[← trueProof valid, ← trueProof tailsChecked]
            else pure #[← trueProof valid]
          Body.applyWith goal.mvarId!
            (if selfTails then ``BodyModule.checkAtWith_sound_selfTails
              else if drops then ``BodyModule.validateAtWith_sound
              else if counted then ``BodyModule.validateAt_sound else ``BodyModule.validate_sound)
            proofs
          let value ← instantiateMVars goal
          return (← mkForallFVars #[entry, entryHeap] type,
            ← mkLambdaFVars #[entry, entryHeap] value, Body.witnessFormat witness)
      let saved ← getEnv
      -- The kernel's rejection may be a runtime exception (deep recursion), which `catch` skips.
      let added? ← tryCatchRuntimeEx
        (some <$> hooks.addTheorem member.bodyReady type value
          ((if tails then tailBodyReadyDoc context.f witness
            else if tailMembers && !array then
              tailMemberBodyReadyDoc context.f member.name witness natCalls
            else bodyReadyDoc header context.f member.name witness natArith counted intArith drops
              natCalls array tailMembers) ++ cellsText ++ filteredText))
        fun e => do
          setEnv saved
          if checkNodes then throw e else pure none
      if let some heartbeats := added? then
        heartbeats? := some heartbeats
        break
    let some heartbeats := heartbeats?
      | throwError "the body validator does not certify the body of the member {member.name}"
    costs := costs.push (member.bodyReady, heartbeats)
  let (claim, claimTheorem) := if shapedOnce then
      (``EndToEnd.HeaderContractOnceShapedModuleCallRefines,
        ``Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked)
    else claimNames header natArith counted intArith drops once tables fields natCalls array
      natAbsTables markedTables
  -- Several members with self calls in tail position: the same claim `claim`, from the module
  -- claim at `tails = true`.
  let claimTheorem := if objectTags then
      ``Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOverWithBoxes_linked
    else if !tailMembers then claimTheorem
    else if array then
      ``Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked
    else if fields then
      ``Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked
    else if natCalls then
      ``Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked
    else ``Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked
  let entryReadyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) inputE
    first.ready
  let excludedE := mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name)
  let impureDecl :=
    mkApp (mkConst ``Lean.Compiler.LCNF.Decl) (mkConst ``Lean.Compiler.LCNF.Purity.impure)
  let checkedE := mkApp (mkConst ``List.nil [0]) impureDecl
  let refinesName := ns ++ `refines
  -- With self calls in tail position (`tails`): the claim `claim` of the module of the declaration
  -- alone by `Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked`, whose
  -- `callees` is `Closing.Input.CalleeEntryReady.countedTailCallee` at the body of `f` and whose
  -- `line` and `bigLets` the kernel decides; with the deep sets (`fields`) by
  -- `Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked` at the names
  -- `bigResultNames`, their bodies (`bigResultMembers_sound`) and the lists `sets`, whose
  -- `deepSetsModule` the kernel decides.
  if tails then
    let bodyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE first.ready
    let programM := mkApp (mkConst ``Closing.Input.program) inputE
    let calleesE ←
      withLocalDeclD `entry blockAllocation fun entry =>
      withLocalDeclD `entryHeap heapType fun entryHeap => do
        let (runtimeE, profileE) ← memberRuntimeProfile drops header inputE programM globalsE
          entry entryHeap natArith intArith
        let idsE := (← inferType profileE).getAppArgs[2]!
        mkLambdaFVars #[entry, entryHeap]
          (← mkAppOptM ``Closing.Input.CalleeEntryReady.countedTailCallee
            #[none, some entryReadyE, some bodyE, some programM, some runtimeE, none, some idsE,
              some declarationsE, some primitivesE, some functionsE, none,
              some (mkApp2 (mkConst first.bodyReady) entry entryHeap)])
    let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let namesE := mkApp (mkConst ``bigResultNames) declarationsE
    let setsE := toExpr sets
    let (tailTheorem, tailText) := if fields then
        (``Closing.Input.CalleeEntryReady.deepSetsNatArithTailCallRefines_linked,
          "deepSetsNatArithTailCallRefines_linked")
      else (``Closing.Input.CalleeEntryReady.countedDropsNatArithTailCallRefines_linked,
        "countedDropsNatArithTailCallRefines_linked")
    let proof := mkAppN (mkConst tailTheorem)
      (#[inputE, entryReadyE, linksE, linkedE, selectionE, slicedE, intSelectedE,
        Calls.natToIntIdsE, intSlicedE, natSelectedE, natSlicedE,
        mkApp (mkConst ``Closing.Input.function) inputE, calleesE, checkedE, excludedE, trueE] ++
        (if fields then
          #[namesE, mkApp3 (mkConst ``bigResultMembers_sound) declarationsE namesE
            (mkApp (mkConst ``bigResultNames_members) declarationsE), setsE, trueE]
        else #[trueE]))
    let type := mkAppN (mkConst claim)
      (#[programE, declarationsE] ++ (if fields then #[setsE] else #[]) ++
        #[mkConst (ns ++ `function), mkConst (ns ++ `declaration), mkConst (ns ++ `code)])
    return costs ++ (← DropsInitialClaim.add hooks refinesName scalar inputE
      (mkConst (ns ++ `declaration)) type proof
      (refinesDoc header ns context.f (ns ++ `declaration) natArith counted intArith drops
          (fields := fields) ++
        s!" The body's calls of `{context.f}` are self calls in tail position, which restart the \
          function at its start: `Closing.Input.CalleeEntryReady.{tailText}` at the body \
          `{first.bodyReady}` \
          (`Closing.Input.CalleeEntryReady.countedTailCallee`), over the function map \
          `Closing.Input.contractCellFunctions`, which has no function at the name of \
          `{context.f}`."))
  let claimType ← inferType (mkConst claimTheorem)
  -- `callees`: at every entry world and entry heap, `Nonempty (ReadyCallee ...)` of every
  -- declaration of the module, at the predicate of the premise of the claim theorem, from the
  -- proof for every member over the program of `f` (`Closing.Input.LineCalleeReady.readyCallee`)
  -- by `List.forall_mem_map`.
  let runtimeArguments ←
    if tables && drops && intArith && !natArith then
      if header then headerRuntime programE else baseArgs false programE
    else if (drops && (natArith || intArith) && !header && !fields) || tables then pure #[]
    else if drops && !header then baseArgs false programE
    else if counted && natArith then baseArgs header programE
    else if header && natArith then ContractHeader.claimBaseArgs true true programE
    else if header then headerRuntime programE
    else if once && !natArith && !intArith && !fields then baseArgs false programE
    else pure #[]
  -- With the Nat arithmetic at once reads, at the inline-closure header or with count steps
  -- (`natArithOnceModuleCallRefinesOver_linked`): `counted` with the premises `noMod` and
  -- `intFree`, decided by the kernel.
  let overOnce := once && natArith && (header || counted)
  -- At the reads of the `Array` table: the arguments of
  -- `countedContractArrayModuleCallRefinesOver_linked` before `callees`, with `unlinked` (no link
  -- names an operation of the table, `Closing.Input.notLinked_of_all` by `decide`) and `changes` by
  -- `rfl`, the base runtime, the projection
  -- identifiers and the `lean_is_scalar` layer of `baseArgs false` at the LP64 header and of
  -- `headerRuntime` at the inline-closure header, the externals of the table from the hook
  -- `arrayExternals?` and `notArray`, `notExtern` and `membersNotArray` by `decide`, at
  -- `drops = true`; with self calls in tail position (`tailMembers`) those of
  -- `countedContractArrayModuleCallRefinesOverWith_linked` at `tails = true`.
  let arrayArguments ← if !array then pure #[] else do
    let some externalsOf := arrayExternals? | throwError "array: no proof of the externals"
    let notLinkedE := mkApp (mkConst ``CertiLean.EndToEnd.Closing.Input.notLinked_of_all) linksE
    let unlinked := mkApp notLinkedE
      (← mkDecideProof (← whnf (← inferType notLinkedE)).bindingDomain!)
    let base ← if header then headerRuntime programE else baseArgs false programE
    let mut arguments := #[inputE, entryReadyE, membersE, linksE, linkedE, unlinked, base[0]!,
      base[2]!, base[1]!, selectionE, slicedE, Calls.natToIntIdsE, natSelectedE, natSlicedE,
      namesNodupE, ← externalsOf programE namesNodupE,
      mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)]
    for _ in [0:3] do
      arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
    arguments := arguments.push (mkConst ``Bool.true)
    pure (if tailMembers then arguments.push (mkConst ``Bool.true) else arguments)
  let arguments ← if array then pure arrayArguments
    else if let some signatureE := signatureE? then do
      -- With shaped members: the signature, `moduleChecked` and `primResults`, decided by the
      -- kernel.
      let arguments := #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
        #[selectionE, slicedE, Calls.natToIntIdsE, signatureE]
      let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
      pure (arguments.push (← mkDecideProof (← binderAt claimType arguments)))
    else if overOnce then do
      let arguments := #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
        #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE, natSelectedE,
          natSlicedE, toExpr counted]
      let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
      pure (arguments.push (← mkDecideProof (← binderAt claimType arguments)))
    else pure <| if counted then
      #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
        (if drops && (natArith || intArith) && !fields then
          #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE]
        else #[selectionE, slicedE, Calls.natToIntIdsE]) ++
        ((natAbsNode?.map (·.claimArgs)).getD #[]) ++
        (if natArith && intArith then #[natSelectedE, natSlicedE, arithSelectedE, arithSlicedE]
          else if natArith then #[natSelectedE, natSlicedE]
          else if drops && intArith then #[arithSelectedE, arithSlicedE] else #[]) ++
        (if drops && (((!natArith || header || fields) && !intArith) || tables) then
          #[mkConst ``Bool.true]
          else #[])
    else #[inputE, entryReadyE, membersE, linksE, linkedE] ++ runtimeArguments ++
      #[selectionE, slicedE, intSelectedE, Calls.natToIntIdsE, intSlicedE] ++
      (if natArith then #[natSelectedE, natSlicedE, noModE]
        else if intArith then #[arithSelectedE, arithSlicedE] else #[])
  -- At once reads: the table and `undeclared`, decided by the kernel; with the ground statics,
  -- both tables.
  let arguments ← if once || tables then do
      let arguments := if tables then arguments ++ #[staticsE, cellsE] else arguments.push cellsE
      let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
      -- With shaped members: `cellResults`, decided by the kernel, and no excluded name.
      if shapedOnce then
        let arguments := arguments.push (← mkDecideProof (← binderAt claimType arguments))
        pure (arguments ++ #[excludedE, checkedE])
      else pure arguments
    else pure arguments
  let inputs := members.toList.map (·.input)
  let calleesType ← binderAt claimType arguments
  let declarationOf := mkConst ``Closing.Input.declaration
  let calleesE ←
    withLocalDeclD `entry blockAllocation fun entry =>
    withLocalDeclD `entryHeap heapType fun entryHeap => do
      let p ← Module.memPredicate (← Meta.instantiateForall calleesType #[entry, entryHeap])
      let pMember ← withLocalDeclD `member inputType fun member =>
        mkLambdaFVars #[member] (mkApp p (mkApp declarationOf member)).headBeta
      let proofs ← members.toList.mapIdxM fun index member => do
        let programM := mkApp (mkConst ``Closing.Input.program) member.input
        let (runtimeM, profileM) ← memberRuntimeProfileWithObjectTags drops header member.input programM globalsE
          entry entryHeap natArith intArith natCalls (← arrayNodup? member.input) natAbsTables
            objectTags
        let idsM := (← inferType profileM).getAppArgs[2]!
        if once || tables then
          -- The callee of the line route (`LineCalleeReady.callee`, unfolded), with the premise
          -- on the cells of `Closing.Input.of_onceCellsCheck` by the kernel's check.
          let some callee ← unfoldDefinition?
              (← Module.generatedCalleeE true member.input member.ready programM runtimeM)
            | throwError "unexpected callee of {member.name}"
          let calleeArguments := callee.getAppArgs
          unless calleeArguments.size == 6 do throwError "unexpected callee {callee}"
          -- With the ground statics: the member of `members` and both tables' checks.
          if tables then
            return (member.input, mkAppN
              (mkConst ``Closing.Input.CalleeEntryReady.tablesModuleCallee)
              #[member.input, calleeArguments[1]!, calleeArguments[2]!, membersE,
                ← WarmModule.memE inputType inputs index, programM, runtimeM,
                calleeArguments[5]!, idsM, declarationsE, primitivesE, functionsE, staticsE,
                cellsE, toExpr counted, toExpr drops, Module.lookupOf member,
                ← WarmModule.boolCheck
                  (mkApp2 (mkConst ``Closing.Input.staticTableCheck) member.input staticsE),
                ← WarmModule.boolCheck
                  (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) member.input cellsE),
                mkApp2 (mkConst member.bodyReady) entry entryHeap])
          let checkedType ← mkEq (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) member.input
            cellsE) (mkConst ``Bool.true)
          let checked ← mkExpectedTypeHint
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
            checkedType
          let externs ← mkAppM ``And.right
            #[mkApp3 (mkConst ``Closing.Input.of_onceCellsCheck) member.input cellsE checked]
          -- With shaped members: the callee of the line route with its counted shaped body.
          if shapedOnce then
            let input ← WarmModule.memE inputType inputs index
            return (member.input, ← ContractOnceShaped.callee (mkApp pMember member.input).headBeta
              callee (Module.lookupOf member) externs
              (mkApp2 (mkConst member.bodyReady) entry entryHeap)
              (if alone member.name then some input else none))
          return (member.input, mkAppN (mkConst ``Closing.Input.CalleeEntryReady.onceCallee)
            #[member.input, calleeArguments[1]!, calleeArguments[2]!, programM, runtimeM,
              calleeArguments[5]!, idsM, declarationsE, primitivesE, functionsE, cellsE,
              toExpr counted, Module.lookupOf member, externs,
              mkApp2 (mkConst member.bodyReady) entry entryHeap])
        if counted then
          let entryReadyM :=
            mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) member.input
              member.ready
          let bodyM :=
            mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) member.input member.ready
          -- With self calls in tail position at `tails = true` (`countedCalleeWith`).
          return (member.input, ← mkAppOptM
            (if tailMembers then ``Closing.Input.CalleeEntryReady.countedCalleeWith
              else ``Closing.Input.CalleeEntryReady.countedCallee)
            (#[none, some entryReadyM, some bodyM, some programM, some runtimeM, none, some idsM,
              some declarationsE, some primitivesE, some functionsE,
              some (Module.lookupOf member)] ++ (if tailMembers then #[none] else #[]) ++
              #[none, some (mkApp2 (mkConst member.bodyReady) entry entryHeap)]))
        let readyCallee := mkAppN (mkConst ``Closing.Input.LineCalleeReady.readyCallee)
          #[member.input, member.ready, programM, runtimeM, idsM, declarationsE, primitivesE,
            functionsE, Module.lookupOf member, mkApp2 (mkConst member.bodyReady) entry entryHeap]
        let .app (.const ``Nonempty _) type := (mkApp pMember member.input).headBeta
          | throwError "unexpected premise {calleesType}"
        return (member.input, mkApp2 (mkConst ``Nonempty.intro [1]) type readyCallee)
      let mapped ← mkAppOptM ``List.forall_mem_map
        #[none, none, some declarationOf, some membersE, some p]
      mkLambdaFVars #[entry, entryHeap]
        (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType pMember proofs])
  -- `notExtern` (at the reads of the `Array` table before `callees`), decided by the kernel;
  -- `lines` by `Closing.Input.contractModuleLines` from the bodies of the members (`rfl`) and the
  -- readiness of each member (`values`).
  let arguments := arguments.push calleesE
  -- At the reads of the `Array` table with self calls in tail position: `nodups`, the distinct
  -- names of the declarations and of the parameters of each, decided by the kernel.
  let arguments ← if array then do
      let nodups ← if tailMembers then pure #[← mkDecideProof (← binderAt claimType arguments)]
        else pure #[]
      pure (arguments ++ nodups ++ #[checkedE, excludedE])
    else do
    let notExtern ← mkDecideProof (← binderAt claimType arguments)
    -- With self calls in tail position: the distinct names of the declarations and of the
    -- parameters of each (`namesNodup`, `parameterNamesNodup`), decided by the kernel.
    let decided ← if tailMembers then do
        let namesNodup ← mkDecideProof (← binderAt claimType (arguments.push notExtern))
        pure #[notExtern, namesNodup,
          ← mkDecideProof (← binderAt claimType (arguments ++ #[notExtern, namesNodup]))]
      else pure #[notExtern]
    pure (arguments ++ decided ++
      (if shapedOnce then #[] else if counted && !once then #[checkedE, excludedE]
        else #[excludedE]))
  let testE := if drops then
      mkApp3 (mkConst ``ContractLine.checkCountedWith) (mkConst ``Bool.true) excludedE checkedE
    else mkApp2 (mkConst (if counted then ``ContractLine.checkCounted else ``ContractLine.check))
      excludedE checkedE
  let value (member : Module.Member) :=
    mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) member.input
      (mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) member.input
        member.ready)
  -- `Closing.Input.contractModuleLines` at the test `test` of the bodies: `rfl` at each member,
  -- with the readiness of each member (`values`).
  let moduleLines (test : Expr) : TermElabM Expr := do
    let linesOf := mkApp2 (mkConst ``Closing.Input.contractModuleLines) membersE test
    let linesOfType ← inferType linesOf
    let memberLines ← Module.forallMem inputType
      (← Module.memPredicate (← binderAt linesOfType #[]))
      (members.toList.map fun member =>
        (member.input, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
          (mkConst ``Bool.true)))
    let values ← Module.forallMem inputType
      (← Module.memPredicate (← binderAt linesOfType #[memberLines]))
      (members.toList.map fun member => (member.input, value member))
    return mkApp2 linesOf memberLines values
  let arguments ← if shapedOnce then pure arguments else
    pure (arguments.push (← moduleLines testE))
  -- With drops: the names `bigResultNames` of the module and the bodies of its names
  -- (`bigResultMembers_sound (bigResultNames_members _)`, for every module; away from the header
  -- the drops claim with the Nat arithmetic fixes them), then `bigLets`, `countedBigLetsModule` at
  -- those names (with projected fields `fields`, `deepSetsModule` at the lists `sets`), decided
  -- by the kernel.
  let namesE := mkApp (mkConst ``bigResultNames) declarationsE
  let bigLetsE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let setsE := toExpr sets
  -- At the marked route: the names `markedNames` and the marking `marksOf (closingMarks P)` as
  -- literals.
  let marksE := mkApp (mkConst ``marksOf) (toExpr markEntries)
  let markedNamesE := toExpr markedNamesList
  -- At the reads of the `Array` table: `immediateBigLets` of every body at the locals that it drops
  -- or passes to a call of the module, by `Closing.Input.contractModuleLines`.
  let immediateE ← if !array then pure bigLetsE else do
    let codeType := mkApp (mkConst ``Lean.Compiler.LCNF.Code)
      (mkConst ``Lean.Compiler.LCNF.Purity.impure)
    moduleLines (← withLocalDeclD `code codeType fun code => do
      mkLambdaFVars #[code] (mkApp3 (mkConst ``immediateBigLets) declarationsE
        (← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``countedDecIds) code,
          mkApp2 (mkConst ``countedCallIds) declarationsE code]) code))
  let arguments := if array then arguments.push immediateE
    else if markedTables then arguments ++ #[markedNamesE, marksE, bigLetsE]
    else if drops && (((natArith || intArith) && !header && !fields) || tables) then
      arguments.push bigLetsE
    else if drops then
      arguments ++ #[namesE,
        mkApp3 (mkConst ``bigResultMembers_sound) declarationsE namesE
          (mkApp (mkConst ``bigResultNames_members) declarationsE)] ++
        (if fields then #[setsE] else #[]) ++ #[bigLetsE]
    else arguments
  -- With the calls of the table: the distinct definition names of the program, its externals of
  -- the table (`Verdict.natExternals`) and the function map without names of the table
  -- (`Closing.Input.contractModuleFunctionsNat_natCallOp`, whose premises on the names of the
  -- declarations and of the links the kernel decides).
  let arguments ← if natCalls then do
      let natFunctionsOf := mkAppN (mkConst ``Closing.Input.contractModuleFunctionsNat_natCallOp)
        #[inputE, membersE, linksE, selectionE, intSelectedE, Calls.natToIntIdsE, natSelectedE]
      let natFunctionsType ← inferType natFunctionsOf
      let notOwn ← mkDecideProof (← binderAt natFunctionsType #[])
      let notMember ← mkDecideProof (← binderAt natFunctionsType #[notOwn])
      let unlinked ← mkDecideProof (← binderAt natFunctionsType #[notOwn, notMember])
      pure (arguments ++ #[namesNodupE, ← Verdict.natExternals programE,
        mkApp3 natFunctionsOf notOwn notMember unlinked])
    else pure arguments
  -- `declaration ∈ members.map Input.declaration` at the declaration of `f`, the head of the list.
  let firstDeclaration := mkApp declarationOf first.input
  let declarationType ← inferType firstDeclaration
  let tail ← mkListLit declarationType
    (members.toList.tail.map fun member => mkApp declarationOf member.input)
  let mem := mkApp3 (mkConst ``List.mem_cons_self [0]) declarationType firstDeclaration tail
  let tailArguments :=
    #[firstDeclaration, mem, mkApp (mkConst ``Closing.Input.code) first.input, value first,
      mkApp (mkConst ``Closing.Input.function) first.input, Module.lookupOf first]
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
        (#[programE, declarationsE] ++ (if fields then #[setsE] else #[]) ++
          #[mkConst (ns ++ `function), mkConst (ns ++ `declaration), mkConst (ns ++ `code)]),
        mkAppN (mkConst claimTheorem) (arguments ++ tailArguments))
  -- With ground statics and no once cells: the claim from the initial memory of the program
  -- (`Closing.Input.contractTablesValueInitialRuns_of_refines` at the claim `proof`), with the
  -- strings of the statics whose pointer globals hold a string (`pointerGroundValue?` with fuel 1,
  -- as the kernel's checks read them), when the kernel passes those checks.
  if tables && !drops && reads.isEmpty then
    let items := (context.evaluation.fileUnit Config.lp64).items
    let strings := statics.toList.filterMap fun (name, cName) =>
      match EmitC.ToClight.pointerGroundValue? items 1 cName with
      | some (.string data) => some (name, data)
      | _ => none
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
    let initial ← tryCatchRuntimeEx
      (some <$> hooks.addTheorem refinesName initialType initialValue
        (initialDoc ns context.f (ns ++ `declaration)))
      fun _ => pure none
    if let some heartbeats := initial then
      return costs.push (refinesName, heartbeats)
  costs := costs ++ (← DropsInitialClaim.add hooks refinesName scalar inputE
    (mkConst (ns ++ `declaration)) type proof
    ((if array then arrayRefinesDoc header ns context.f (ns ++ `declaration)
      else refinesDoc header ns context.f (ns ++ `declaration) natArith counted intArith drops
        (!reads.isEmpty) tables fields natCalls natAbsTables markedTables) ++
        (if tailMembers then s!" The bodies' self calls in tail position restart their \
          functions at their start: \
          `{claimTheorem.replacePrefix `CertiLean.EndToEnd .anonymous}`, with the members \
          certified at `tails = true` (`Closing.Input.CalleeEntryReady.countedCalleeWith`) and \
          the distinct names of the declarations and of their parameters decided by the kernel."
          else "")))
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
  try
    return .ok
      (← certifyWithRoots memberRoots hooks context header headers linksE linkedE reads
        arrayExternals? recorded (shapedOnce := false))
  catch error =>
    setEnv env
    let message ← error.toMessageData.toString
    -- A member with an object `cases` at the inline-closure header: the route with the shaped
    -- validator (`certifyWithRoots` at `shapedOnce`), at the once reads, or at none for a module with
    -- callees (a body alone keeps the single-body routes), keeping the first error when it fails.
    unless header && (!reads.isEmpty || context.members.length > 1) &&
        (message.splitOn "(`BodyModule.validateShaped`)").length > 1 do
      return .error message
    try
      return .ok (← certifyWithRoots memberRoots hooks context header headers linksE linkedE reads
        arrayExternals? recorded (shapedOnce := true))
    catch shapedError =>
      setEnv env
      -- Without members that the shaped validator takes, the route fails as before.
      let shapedMessage ← shapedError.toMessageData.toString
      if shapedMessage == message then return .error message
      return .error (message ++ "; with the shaped validator: " ++ shapedMessage)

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

/-- The reason `reason` of a rejection without the shaped routes (`certifyRecordedCosting`), with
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
