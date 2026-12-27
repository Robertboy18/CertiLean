/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Concrete.Heap.IntBuilderSite
public meta import CertiLean.EndToEnd.Rows.NatArithDropsReads

public import CertiLean.Contract.Rows.Nat.CallDropsModule
public import CertiLean.EndToEnd.Rows.IntBuilderReached
public import CertiLean.EndToEnd.Rows.NatArithDropsReads
public import CertiLean.Tactic.Certify.Array.Header
public import CertiLean.Tactic.Certify.Contract.OnceShaped
public import CertiLean.Tactic.Certify.ReleasedRoute
public import CertiLean.Tactic.Certify.SelfTail
public import CertiLean.Tactic.Rows.Contract

/-!
# The candidates of the contract module route

Which bodies the contract module route (`Tactic.Certify.ContractModule`) may take: the tests on the calls, the
count steps, the reads and the self calls of the members, and `candidate`. They run in the compiler and prove
nothing; the kernel checks the certificates of the route.
-/

public meta section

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

/-- A body that combines absolute values and Nat table calls needs counted
validation even in the absence of arithmetic or comparison header functions. -/
private def absCalls (calls : List Name) : Bool :=
  calls.any Calls.natAbsNames.contains &&
    Source.Model.NatCallOp.all.any fun op => calls.contains op.name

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
`Int.natAbs` and otherwise only comparisons of the contract registry and the `Nat` and `Int`
arithmetic of `lean.h` (`Calls.natArithNames`, `intArithName`), and no other function of `Int`
(`callsIntOther` at `Calls.natAbsNames`): the route of both tables with the calls of
`Int.natAbs` (`natAbs` in `certify`); or it reads a closed term through a once cell (also at a projection),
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
        (noOnce && absCalls calls) || (!ContractLine.checkCounted [] [] code && !callsIntOther code) ||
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
                intArithName name || EmitC.NatArithClight.Kind.all.any fun kind =>
                  (Calls.natArithNames kind).contains name) ||
          (callsIntRemainder code && !noOnce &&
            ContractLine.check [] [] code &&
            (Module.codeCalls code).all fun name =>
              CallResultType.contractNames.contains (Source.canonical name) ||
                EmitC.IntArithClight.Kind.all.any fun kind =>
                  (Calls.intArithNames kind).contains name)
      | .extern _ => false
    | none => false

/-- Whether, at the inline-closure header (`header`), the definition at `index` is a body that
reads fields in front of checked drops (`EndToEnd.countedReadsBody` of its declaration alone).
`Verdict` tries the contract module route for such a body also when it fails the line test. -/
def readsAlone (header : Bool) (evaluation : Evaluation) (index : Nat) : Bool :=
  header && evaluation.definitions[index]?.any fun definition =>
    match definition.declaration.value with
    | .code code => EndToEnd.countedReadsBody [definition.declaration] code
    | .extern _ => false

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

/-- Whether the contract module route takes the definition `index` of `evaluation`, which makes self
calls in tail position (`SelfTail.tailCalls`), in its module (`Module.members?` with `moduleAlone`)
of several definitions, or of one whose body calls an operation of the table of the exported `Nat`
runtime functions (`callsNatTable`), whose bodies pass `tailBodies` with the calls of the table:
`certify` certifies every member at `tails = true`, with the claim of
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleTailsCallRefines_linked`, with the deep
sets `Closing.Input.CalleeEntryReady.deepSetsNatArithModuleTailsCallRefinesOver_linked`, or with the
calls of the table
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleTailsCallRefines_linked`. Also a module, of
one definition or more, in which a body calls a function of the `Array` table
(`ArrayHeader.callsArray`): `certify` takes it at the reads of the table with drops and the Nat
arithmetic (`tailMembers` and `array`), with the claim of
`Closing.Input.CalleeEntryReady.countedContractArrayModuleCallRefinesOverWith_linked` at
`tails = true`. -/
def tailModule (evaluation : Evaluation) (index : Nat) : Bool :=
  SelfTail.tailCalls evaluation index &&
    match Module.members? evaluation index (moduleAlone evaluation index) with
    | some members => (members.length > 1 || callsNatTable evaluation members) &&
      tailBodies evaluation members (natCalls := true) ||
      members.any fun i => (evaluation.definitions[i]?).any fun definition =>
        match definition.declaration.value with
        | .code code => ArrayHeader.callsArray code
        | .extern _ => false
    | none => false

/-- Recognize the arithmetic-helper route before constructing any proof
terms. The kernel rechecks both halves at the real cell and function tables. -/
def builderCandidate (declarations : List (Decl .impure)) (reads : List Name) : Bool :=
  match declarations with
  | [caller, helper] =>
    match caller.value, helper.value with
    | .code body, .code m =>
      match IntBuilder.find? helper.name body with
      | some s =>
        s.sourceCheck [helper] reads caller.params.toList helper m &&
        ContractLine.checkCountedWith true [] [] m &&
        warmBigLetsModule [helper] reads &&
        !warmBigLetsModule declarations reads
      | none => false
    | _, _ => false
  | _ => false

/-- Extract the argument vector from the already parsed binding. The kernel
also checks the full application equation, including the helper name. -/
def builderArgs (site : IntBuilder.Site) : Array (Arg .impure) :=
  match site.call.value with
  | .fap _ args => args
  | _ => #[]

/-- Lookup in the same order as the generated lists of targets. -/
def builderIndex (rows : List (Name × Nat)) (name : Name) : Nat :=
  (rows.lookup name).getD 0

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) is a candidate
of the contract module route, and then whether its module is evaluated with the inline-closure
header: `f` reaches other definitions with impure bodies (`Module.memberBodies?`), or is the module
of its definition alone (`moduleAlone`: it calls itself, fails `ContractLine.checkCounted [] []`, or
reads ground statics, or once cells with an `Int` comparison or a comparison of a once read, and
calls only `Nat` and `Int` comparisons and functions with a header row), every body of the module
passes `ContractLine.check [] []` (a body may call a member), or every body passes
`ContractLine.checkCounted [] []` (then `certify` certifies the module with count steps) or
`ContractLine.checkCountedWith true [] []` (with count steps and drops) with the `let`s of
`countedBigLetsModule` at `bigResultNames`
(`Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked`, with the Nat arithmetic
`countedDropsNatArithModuleCallRefines_linked`) or with the projections, calls and `let`s of
`deepSetsModule` at the lists `deepSetsOf` and `bigResultNames`
(`Closing.Input.CalleeEntryReady.deepSetsModuleCallRefinesOver_linked`, with the Nat arithmetic
`deepSetsNatArithModuleCallRefinesOver_linked`), and one of them calls a comparison of the contract
registry or an arithmetic operation (`ContractHeader.callsContract`), with `registry` (the pass
`Verdict.Last.registry`) an `ofNat` or `ofInt` conversion of the registry
(`Contract.callsRegistry`), `Int.ofNat` (`Module.codeCalls`) or, with drops, a remainder of the
`Int` arithmetic of `lean.h` (`callsIntRemainder`), also without drops at either header when a body
reads a closed term through a once cell and none calls `Int.ofNat` or another function of `Int`
(`remainderReads`, taken by `remainderCells` of `certify`); a body of a single declaration that
calls `Int.ofNat` is left to the call route at the dispatcher (`Calls.dispatcherNodes`) unless a
body that calls a comparison, an arithmetic operation or a remainder fails
`ContractLine.checkCounted [] []`, no body projects or unboxes an object and no body calls a
function of `Int` or of a signed fixed-width integer type other than `Int.ofNat`, the `Int`
comparisons of the contract registry and the `Int` arithmetic of `lean.h` (`callsIntOther`;
`withDrops`: the validator of the call route leaves a hole at that call, and `certify` takes the
module with drops and `lean_nat_to_int` at the LP64 header, with that `Int` arithmetic when a body
calls it; an `Int16` comparison, another operation or a conversion stays at the dispatcher, whose
rows take it), and the header is taken when one of them projects or unboxes an object
(`Module.projects`). So is a body alone that reads fields in front of checked drops
(`EndToEnd.countedReadsBody`) and calls the Nat arithmetic, with no once read, `Int.ofNat` or other
function of `Int`. A candidate that the route does not take, such as a module with count steps
(`countSteps`) whose bodies call a name of `Calls.natToIntNames`, which `certify` rejects, is
decided again without the route (`Declaration.certifyRecordedCostingWithMembers`), where the call route at the
dispatcher may take it. -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (registry : Bool := false) : Option Bool :=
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
          let calls := all.any ContractHeader.callsContract ||
            registry && all.any Contract.callsRegistry ||
            (alone && absCalls (Module.codeCalls code))
          let intCalls := all.any (callsIntOther · (declarations.map (·.name)))
          let header := all.any Module.projects
          let withDrops := !header && !intCalls && all.any fun body =>
            (ContractHeader.callsContract body || callsIntRemainder body) &&
              !ContractLine.checkCounted [] [] body
          let remainderReads := !intCalls && !ofNat && all.any callsIntRemainder &&
            all.any fun body => !(Once.codeReads evaluation.functions body).isEmpty
          -- A body alone with field reads in front of checked drops and the Nat arithmetic.
          if all.length == 1 && members.length == 1 && !ofNat && !intCalls &&
              (Once.codeReads evaluation.functions code).isEmpty &&
              EndToEnd.countedReadsBody declarations code &&
              EmitC.NatArithClight.Kind.all.any (Calls.callsNatArith · code) then
            some true
          else if header && declarations.length == 2 && builderCandidate declarations
              ((all.flatMap (Once.codeReads evaluation.functions)).map (·.name)) then
            some true
          else if all.length == members.length && (all.all (ContractLine.check [] []) ||
              all.all (ContractLine.checkCounted [] []) ||
              (all.all (ContractLine.checkCountedWith true [] []) &&
                (countedBigLetsModule declarations (bigResultNames declarations) ||
                  deepSetsModule declarations
                    (deepSetsOf declarations (bigResultNames declarations))
                    (bigResultNames declarations)))) &&
              (!ofNat || members.length > 1 || withDrops) &&
              (ofNat || calls || withDrops || remainderReads) ||
              registry && all.length == members.length &&
                ReleasedRoute.takes evaluation declarations then
            some header
          else none
        | _ => none
      | _, _, _ => none
    | none => none
  | _ => none

/-- The contract candidate with explicit measured members. Empty roots retain `candidate`. -/
def candidateWithRoots (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (memberRoots : List Name := []) (registry : Bool := false) : Option Bool :=
  if memberRoots.isEmpty then candidate lp64Compiled? f registry else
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
          let calls := all.any ContractHeader.callsContract ||
            registry && all.any Contract.callsRegistry ||
            (alone && absCalls (Module.codeCalls code))
          let intCalls := all.any (callsIntOther · (declarations.map (·.name)))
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
              (ofNat || calls || withDrops || remainderReads) ||
              registry && all.length == members.length &&
                ReleasedRoute.takes evaluation declarations then
            some header
          else none
        | _ => none
      | _, _, _ => none
    | none => none
  | _ => none

end CertiLean.Tactic.Certify.ContractModule
