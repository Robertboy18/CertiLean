/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Int.ArithForward
public meta import CertiLean.EndToEnd.Closing.Counted.Initial

public import CertiLean.Tactic.Certify.ContractModule.Profile

/-!
# The plan of the contract module route

`Request` has the arguments of the route and `plan` settles which claim it states: the runtime contracts, the
count steps, the tables of statics and once cells, and the self tail calls (`Plan`). It adds the inputs of the
members. It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The type of an entry world. -/
def blockAllocation : Expr := mkConst ``BlockAllocation

/-- The type of an entry heap. -/
def heapType : Expr := mkConst ``CertiLean.Runtime.Heap

/-- The arguments of the contract module route (`certifyWithRoots`). -/
structure Request where
  /-- The members that the claim must also certify. -/
  memberRoots : List Name
  /-- How the route adds definitions and theorems. -/
  hooks : Module.Hooks
  /-- The declaration, its evaluation and its members. -/
  context : Module.Context
  /-- Whether the header is the one with the inline closure. -/
  header : Bool
  /-- The functions of `lean.h` with a header row that the module calls. -/
  headers : List Calls.HeaderNode
  /-- Their links. -/
  linksE : Expr
  /-- The proof that each link is one of its row. -/
  linkedE : Expr
  /-- The proof of the externals of the `Array` table. -/
  arrayExternals? : Option (Expr → Expr → TermElabM Expr)
  /-- The recorded declarations. -/
  recorded : Array (Decl .impure)
  /-- The namespace of the certificates, when it is not `f.certified`. -/
  ns? : Option Name
  /-- The claim with releases of owned objects of any kind. -/
  released : Bool
  /-- Whether the claim at the reached memories is left out. -/
  beside : Bool

/-- What the route claims about the module, settled from its bodies before any certificate. -/
structure Plan where
  /-- The declarations of the module, in the order of the members. -/
  declarations : List (Decl .impure)
  /-- The declarations as an expression. -/
  declarationsE : Expr
  /-- The bodies of all members. -/
  bodies : List (Code .impure)
  /-- The namespace of the certificates. -/
  ns : Name
  /-- The kernel cost of the inputs of the members. -/
  costs : Array (Name × Nat)
  /-- The type of an input. -/
  inputType : Expr
  /-- The input of `f`. -/
  inputE : Expr
  /-- The program of `f`. -/
  programE : Expr
  /-- The first member, which is `f`. -/
  first : Module.Member
  /-- The members that the table of the module certifies. -/
  members : Array Module.Member
  /-- Their inputs as a list. -/
  membersE : Expr
  /-- The global information of the declarations. -/
  globalsE : Expr
  /-- The primitives of the source model over the declarations. -/
  primitivesE : Expr
  /-- The proof that the definition names of the program are distinct. -/
  namesNodupE : Expr
  /-- That proof for a member, at the reads of the `Array` table. -/
  arrayNodup? : Expr → MetaM (Option Expr)
  /-- Whether the caller of a certified builder is proved apart from the helpers. -/
  builder : Bool
  /-- Whether a body calls an operation of the `Array` table. -/
  arrays : Bool
  /-- The claim at the reads of the `Array` table. -/
  array : Bool
  /-- Whether a body calls `Int.ofNat`. -/
  callsNatToInt : Bool
  /-- The claim with count steps. -/
  counted : Bool
  /-- The claim with drops. -/
  drops : Bool
  /-- Whether a body calls `Int.natAbs` at the LP64 header. -/
  natAbs : Bool
  /-- Whether the claim has the contracts of the `Nat` arithmetic. -/
  natArith : Bool
  /-- The kinds of the `Nat` arithmetic that the bodies call. -/
  natArithNodes : List Calls.NatArithNode
  /-- Their selection. -/
  natSelectedE : Expr
  /-- Their slices. -/
  natSlicedE : Expr
  /-- Whether the claim has the contracts of the `Int` arithmetic. -/
  intArith : Bool
  /-- The kinds of the `Int` arithmetic that the bodies call. -/
  intArithNodes : List Calls.IntArithNode
  /-- Their selection. -/
  arithSelectedE : Expr
  /-- Their slices. -/
  arithSlicedE : Expr
  /-- The claim with the calls of the `Nat` table. -/
  natCalls : Bool
  /-- The calls of the `Nat` table together with `Int.natAbs`. -/
  absExternal : Bool
  /-- The counted claim with typed tagged boxes. -/
  objectTags : Bool
  /-- The claim at projected parameter fields. -/
  fields : Bool
  /-- The lists of those fields. -/
  sets : DeepSets
  /-- Whether every parameter of `f` has a scalar type. -/
  scalar : Bool
  /-- The marking of the call positions. -/
  markEntries : List (Name × List Nat)
  /-- The members whose results are big numbers. -/
  markedNamesList : List Name
  /-- Whether the marking has every position. -/
  forward : Bool
  /-- The claim at that marking with both tables. -/
  markedTables : Bool
  /-- One definition with self calls in tail position. -/
  tails : Bool
  /-- A module of which a member has self calls in tail position. -/
  tailMembers : Bool
  /-- Either of the two. -/
  selfTails : Bool
  /-- The ground statics that the bodies read. -/
  statics : Array (Name × String)
  /-- The closed terms that the claim reads through once cells. -/
  reads : List Once.Read
  /-- Whether the module reads closed terms with count steps. -/
  countedReads : Bool
  /-- The claim with once cells and no statics. -/
  once : Bool
  /-- The claim with the tables of statics and once cells. -/
  tables : Bool
  /-- Those tables with drops. -/
  dropsTables : Bool
  /-- One body with field reads in front of its drops. -/
  readsDropsRoute : Bool
  deriving Inhabited

/-- The plan of the route for `request`, at the once reads `reads` of the bodies, with the shaped validator
when `shapedOnce`. It throws when no claim of the route has the shape of the module. -/
def plan (request : Request) (reads : List Once.Read) (shapedOnce : Bool) : TermElabM Plan := do
  let { memberRoots, hooks, context, header, arrayExternals?, recorded, ns?, released, .. } := request
  let ns := ns?.getD (certileanNamespace (← getEnv) context.f)
  let inputType := mkConst ``Closing.Input
  let inputE := mkConst (ns ++ `input)
  let programE := mkConst (ns ++ `program)
  let declarations := context.members.filterMap fun i =>
    (context.evaluation.definitions[i]?).map (·.declaration)
  let bodies := declarations.filterMap fun declaration =>
    match declaration.value with
    | .code code => some code
    | .extern _ => none
  -- A linked helper can itself live under Int. Its body is checked as a member,
  -- so only calls outside the module need an integer runtime contract.
  let memberNames := declarations.map (·.name)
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
  let arrays := !callsNatToInt && arrayExternals?.isSome && bodies.any ArrayHeader.callsArray
  -- With releases of owned objects of any kind (`released`, a module of `ReleasedRoute.takes`):
  -- the claim `ReleasedModuleCallRefinesOver arrays`, at the runtime, the profile and the function
  -- map of the reads of the `Array` table (`array`) with or without a call of the table, and with
  -- no marking of the call positions.
  let array := arrays || released
  -- With count steps and without drops, a module whose bodies read closed terms through once
  -- cells and call no function of `Int` other than its comparisons of the contract registry
  -- (`callsIntOther`), no `Int.ofNat`, no `Int` arithmetic and no Nat arithmetic of `lean.h`
  -- (`cellsCounted`): the route of the tables with drops (`dropsTables`), whose theorem holds at
  -- every value of `drops`. At the LP64 header and without the `Array` table, the same with the
  -- `Int` arithmetic of `lean.h` when a body calls a comparison of the contract registry
  -- (`callsComparison`): the route of both tables with both arithmetics (`natIntTables`).
  -- With the calls of `Int.natAbs` (a name of `Calls.natAbsNames`) at the LP64 header, also
  -- without count steps and with the `Int` arithmetic of `lean.h`: the same route with
  -- `lean_nat_abs` (`natAbsTables`).
  let natAbs := !header && bodies.any fun body =>
    (Module.codeCalls body).any Calls.natAbsNames.contains
  let cellsCounted := (counted || natAbs) && !drops && !callsNatToInt &&
    !bodies.any (callsIntOther · (if natAbs then Calls.natAbsNames ++ memberNames else memberNames)) &&
    (!(EmitC.IntArithClight.Kind.all.any fun kind => bodies.any (Calls.callsIntArith kind)) ||
      natAbs || counted && !header && !array && bodies.any callsComparison) &&
    !(EmitC.NatArithClight.Kind.all.any fun kind => bodies.any (Calls.callsNatArith kind)) &&
    bodies.any fun body => !(Once.codeReads context.evaluation.functions body).isEmpty
  -- Without count steps and drops, a module whose bodies read closed terms through once cells and
  -- call a remainder of the `Int` arithmetic of `lean.h` (`callsIntRemainder`, whose calls the
  -- route takes only with drops, at their program facts `IntArithRun.SliceCore`), and no Nat
  -- arithmetic, `Int.ofNat` or other function of `Int` (`callsIntOther`)
  -- (`remainderCells`): the route of both tables with drops and the `Int` arithmetic
  -- (`dropsTables`), whose theorem holds at every value of `drops` and of `counted`.
  let remainderCells := !counted && !drops && !callsNatToInt &&
    !bodies.any (callsIntOther · memberNames) && bodies.any callsIntRemainder &&
    !(EmitC.NatArithClight.Kind.all.any fun kind => bodies.any (Calls.callsNatArith kind)) &&
    bodies.any fun body => !(Once.codeReads context.evaluation.functions body).isEmpty
  let drops := drops || array || cellsCounted || remainderCells
  let counted := counted || cellsCounted || remainderCells || array
  let (callees, calleeCosts) ← Module.addMembersWithRoots memberRoots hooks context header
  let mut costs : Array (Name × Nat) := calleeCosts
  let members : Array Module.Member :=
    #[{ name := context.f, input := inputE, ready := mkConst (ns ++ `ready),
        bodyReady := ns ++ `body_ready }] ++ callees
  -- The claim with releases (`released`) has its own names beside the other claims: the body facts
  -- `released_ready` of the members and `f.certified.released`.
  let members := if released then members.map fun member =>
      { member with bodyReady := member.bodyReady.modifyBase Name.getPrefix ++ `released_ready }
    else members
  let first := members[0]!
  -- The enclosing caller is proved separately. Only the helpers can be recursively invoked.
  let builder := header && counted && drops && !array && !callsNatToInt && !callsTable &&
    builderCandidate declarations (reads.map (·.name))
  let members := if builder then callees else members
  let declarations := if builder then declarations.drop 1 else declarations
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
  -- the result of a call of a member of `markedNames` to a decrement. Without the conditions on
  -- the `Int` arithmetic and on `countedBigLetsModule` (`markedAt`), the same marking at the LP64
  -- header, with or without the `Int` arithmetic: below at `markedTables`.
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
  let needsMarks := !array && drops && counted && !natArith && !callsNatToInt &&
    !callsTable && !warmReads.isEmpty && !warmBigLetsModule declarations warmReads
  let markedAt := needsMarks &&
    markedWarmModule declarations warmReads markedNamesList (marksOf markEntries)
  -- The least marking only tracks drops and calls. If a numeric result can
  -- forward a parameter, retry the arithmetic route with all positions checked.
  -- The kernel validates the marking, the named results and the cell reads.
  let (markEntries, markedNamesList, forward) :=
    if needsMarks && !markedAt && !natAbs && callsIntKinds &&
        countedBigLetsModule declarations bigNames then
      let entries := declarations.map fun d => (d.name, List.range d.params.size)
      let names := bigNames.filter fun name => !warmReads.contains name
      if forwardingWarm declarations warmReads names (marksOf entries) then (entries, names, true)
      else (markEntries, markedNamesList, false)
    else (markEntries, markedNamesList, false)
  let marked := forward ||
    markedAt && callsIntKinds && (header || !countedBigLetsModule declarations bigNames)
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
  -- At the reads of the `Array` table: the marking `marksOf (closingMarks P)` is closed for the module
  -- (`closedMarks`), every body passes `immediateBigLets` at the locals that it drops or passes at a
  -- marked position of a call, and the program defines the C function of no
  -- operation of the table other than the reads and the owned reads `getInternal`, `uget`,
  -- `getBang` and `thunkGet` (`ArrayCall.readOp`), by the kernel's reduction of
  -- `ArrayCall.definesOps`.
  if array && !released then
    let immediate := declarations.all fun declaration => match declaration.value with
      | .code code => immediateBigLets declarations
        (countedDecIds code ++ countedCallIdsAt (marksOf markEntries) code) code
      | .extern _ => true
    unless closedMarks declarations (marksOf markEntries) do
      throwError "array: the marking of the call positions of the module is not closed \
        (`closedMarks`)"
    unless immediate do
      throwError "array: a `let` of a body of the module that the body drops calls an operation \
        of the `Array` table whose result can be a heap address (`immediateBigLets`)"
    let changesE := mkApp2 (mkConst ``Tactic.Certify.ArrayCall.definesOps)
      (mkLambda `op .default (mkConst ``Source.Model.ArrayOp)
        (mkApp (mkConst ``Bool.not) (mkApp (mkConst ``Tactic.Certify.ArrayCall.readOp) (.bvar 0))))
      programE
    unless ← Body.kernelTrue (mkApp (mkConst ``Bool.not) changesE) do
      throwError "array: the program defines the C function of an operation of the `Array` table \
        other than the reads and the owned reads `getInternal`, `uget`, `getBang` and `thunkGet` \
        (`ArrayCall.readOp`)"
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
  -- the calls of the table and self tail calls, and with `Int.ofNat` only with the Nat or the
  -- `Int` arithmetic, a
  -- module that reads ground statics or closed terms takes both tables too (`dropsTables`): the
  -- claim `CountedDropsTablesModuleCallRefines`, with the Nat arithmetic
  -- `CountedDropsNatArithTablesModuleCallRefines`, with the `Int` arithmetic
  -- `CountedDropsIntArithTablesModuleCallRefines`, whose `let`s pass `warmBigLetsModule` at the
  -- names of the tables. At the inline-closure header only with the `Int` arithmetic and `let`s
  -- that pass `warmBigLetsModule`: `HeaderCountedDropsIntArithTablesModuleCallRefines`. With the
  -- calls of `Int.natAbs` (`natAbs`) also a module that reads neither: both tables are then empty
  -- (the theorems hold at every two tables), as for the bodies of other modules compiled without
  -- closed terms.
  let dropsTables := drops && counted && (!header || intArith) &&
    !fields && !array && !natCalls && !selfTails && (natArith || intArith || !callsNatToInt) &&
    (!statics.isEmpty || !reads.isEmpty || natAbs) &&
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
  -- With drops and count steps at the LP64 header without the tables, a module whose bodies call
  -- the Nat arithmetic (or the calls of the table, `natCalls`) and a kind of the `Int` arithmetic
  -- of `lean.h`, without `Int.natAbs`, projected fields, the `Array` table and self tail calls
  -- (`natIntDrops`): its `let`s pass `countedBigLetsModule` at `bigResultNames`, so a body may
  -- drop the result of a call of another member. The runtime `NatArithRun.extend
  -- (IntArithRun.extend (dispatcher program) ghost) ghost` (with the calls of the table
  -- `NatExternal.extend` over the same `Int` layer), the profile `BodyProfile.natIntArithAt`
  -- (`BodyProfile.natCallIntArithAt`), the function map
  -- `Closing.Input.contractModuleTableFunctionsNatInt` at empty tables and the claim
  -- `CountedDropsNatIntArithModuleCallRefines` (`CountedDropsNatCallIntArithModuleCallRefines`).
  -- At empty static tables the Nat external profile can also carry both
  -- arithmetic selections alongside the absolute-value contract.
  let absExternal := natAbs && natCalls && !selfTails && warmReads.isEmpty
  let natIntDrops := drops && counted && !header && natArith && callsIntKinds &&
    (!natAbs || absExternal) &&
    !fields && !array && !selfTails && !marked && !dropsTables && !shapedOnce
  -- At the inline-closure header the `Int` arithmetic goes only with both tables
  -- (`HeaderCountedDropsIntArithTablesModuleCallRefines`); without them the module takes the
  -- route it takes without the `Int` arithmetic.
  let intArithNodes := if header && !dropsTables then [] else intArithNodes
  -- With the Nat arithmetic at both tables, without the calls of `Int.natAbs`, the kinds of the
  -- `Int` arithmetic that the bodies call as well (`natArith && intArith`): the runtime
  -- `NatArithRun.extend (IntArithRun.extend (dispatcher program) ghost) ghost`, the profile
  -- `BodyProfile.natIntArithAt`, the function map `Closing.Input.contractModuleTableFunctionsNatInt`
  -- and the claim `CountedDropsNatIntArithTablesModuleCallRefines`.
  let intArithNodes ← if natIntTables || natIntDrops then
      (EmitC.IntArithClight.Kind.all.filter fun kind =>
        bodies.any (Calls.callsIntArith kind)).filterMapM fun kind =>
      Calls.intArithNode? context.evaluation inputE namesNodupE header kind
    else pure intArithNodes
  let intArith := !intArithNodes.isEmpty
  -- The marked route (`marked`) at both tables with the `Int` arithmetic, and at the LP64 header
  -- the marking `markedAt` at both tables, with or without the `Int` arithmetic, where the
  -- `let`s fail `warmBigLetsModule` (`markedTables`): the claim of
  -- `countedMarkedIntArithTablesModuleCallRefines_linked`, without the `Int` arithmetic of
  -- `countedMarkedTablesModuleCallRefines_linked`, at the names, the marking and
  -- `markedWarmModule` at the names of the tables, decided by the kernel.
  let markedTables := (marked && dropsTables && intArith) || (markedAt && dropsTables && !header)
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
  -- At the header, a body alone with field reads in front (`EndToEnd.countedReadsBody`): its member
  -- is certified on the rest after the reads, at `countedDropsNatArithReadsCallRefines_linked`.
  let readsDropsRoute := header && drops && counted && natArith && !intArith && !array &&
    !natCalls && !selfTails && !fields && !marked && !once && !tables && !callsNatToInt &&
    (match bodies with
      | [body] => EndToEnd.countedReadsBody declarations body
      | _ => false)
  return { declarations, declarationsE, bodies, ns, costs, inputType, inputE, programE, first, members,
           membersE, globalsE, primitivesE, namesNodupE, arrayNodup?, builder, arrays, array, callsNatToInt,
           counted, drops, natAbs, natArith, natArithNodes, natSelectedE, natSlicedE, intArith,
           intArithNodes, arithSelectedE, arithSlicedE, natCalls, absExternal, objectTags, fields, sets,
           scalar, markEntries, markedNamesList, forward, markedTables, tails, tailMembers, selfTails,
           statics, reads, countedReads, once, tables, dropsTables, readsDropsRoute }

end CertiLean.Tactic.Certify.ContractModule
