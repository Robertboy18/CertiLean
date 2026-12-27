/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Rows.Contract

/-!
# The docstrings of the contract module route

The texts that the contract module route of `certilean` (`ContractModule.certify`) attaches
to the theorems it adds: the body facts of the members (`bodyReadyDoc`, `tailBodyReadyDoc`,
`tailMemberBodyReadyDoc`), the claims (`refinesDoc`, `arrayRefinesDoc`) and the claim at the
initial memory (`initialDoc`). They are strings only; nothing is proved here.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.ContractModule

open Lean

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
    else if tables && drops && natAbs && marked then "CountedMarkedNatAbsTables"
    else if tables && drops && natAbs then "CountedDropsNatAbsTablesModuleCallRefines"
    else if tables && drops && natArith && intArith then
      "CountedDropsNatIntArithTablesModuleCallRefines"
    else if tables && drops && natArith then "CountedDropsNatArithTablesModuleCallRefines"
    else if tables && drops && intArith && marked then
      (if header then "Header" else "") ++ "CountedMarkedIntArithTablesModuleCallRefines"
    else if tables && drops && intArith then
      (if header then "Header" else "") ++ "CountedDropsIntArithTablesModuleCallRefines"
    else if tables && drops && marked then "CountedMarkedTablesModuleCallRefines"
    else if tables && drops then "CountedDropsTablesModuleCallRefines"
    else if tables then "ContractTablesModuleCallRefines"
    else if natCalls && natAbs then "Closing.Input.CountedDropsNatAbsCallRefines"
    else if natCalls && intArith then "Closing.Input.CountedDropsNatCallIntArithModuleCallRefines"
    else if natCalls then "Closing.Input.CountedDropsNatCallModuleCallRefines"
    else if fields then
      (if header then "Header" else "") ++ "DeepSets" ++
        (if natArith then "NatArith" else "") ++ "ModuleCallRefines"
    else if drops then
      (if natArith && intArith && !header then
          "Closing.Input.CountedDropsNatIntArithModuleCallRefines"
        else if natArith then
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
  let nat := if natCalls && natAbs then
      " and the contracts of Nat and Int arithmetic, the Nat runtime table and `Int.natAbs`"
    else if natCalls then
      " and the contracts of the Nat arithmetic of `lean.h` and of the table of the exported `Nat` \
        runtime functions"
    else if natArith && natAbs then
      " and the contracts of the Nat and `Int` arithmetic of `lean.h` and of the slow path of \
        `Int.natAbs`"
    else if natArith then " and the contracts of the Nat arithmetic of `lean.h`"
    else if natAbs then
      " and the contracts of the `Int` arithmetic of `lean.h` and of the slow path of `Int.natAbs`"
    else if intArith then " and the contracts of the `Int` arithmetic of `lean.h`"
    else ""
  let base := if header then
      s!"DataRuntime EndToEnd.dispatcherBase {ns ++ `program} \
        Program.GeneratedMainInlineHeader.identifiers.projection"
    else s!"EndToEnd.dispatcher {ns ++ `program}"
  let layer := if natCalls then "NatExternal" else if natArith then "NatArithRun"
    else "IntArithRun"
  let runtime := if drops && natAbs && natArith then
      s!"ContractLayer.extend ({layer}.extend (NatAbs.extend (IntArithRun.extend ({base}) \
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
    of `EndToEnd.{over}`, compiler IR → C refinement under the contract scope{nat}){cells}: for every entry \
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
    state with the object of every static (`EndToEnd.ContractTablesValueInitialRuns`, compiler IR → C refinement \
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
    `EndToEnd.CountedContractArrayModuleCallRefinesOver`, compiler IR → C refinement under the contract scope, the \
    contracts of the Nat arithmetic of `lean.h` and those of the `Array` table): for every entry \
    world `entry` and entry heap `entryHeap`, every terminating run of the body at the source \
    model with the `Array` calls whose calls of a member run its body, entered with arguments \
    that are big numbers in the caller state at the parameters that it drops or passes to a call \
    at a position of the marking `closingMarks` (`countedBigArgumentsAt`), is a `ClightCallRunAt` of the function in \
    `clightModel {ns ++ `program} (EndToEnd.{runtime} {ns ++ `program} \
    (MpzGhost.withMalloc entry entryHeap).headed)` under the counts of the caller's objects \
    (`WithCounts 0`), the tie of the ghost (`MpzTied`) and the read tie of the array and string \
    objects (`ArrayCall.ReadTie` at `ArrayCall.StringsDefined`). The ghost reads the blocks of the \
    entry world from the entry heap and every other block as a `malloc` object with the \
    big-number header (`MpzGhost.withMalloc`). The definitions of the program at the C names of \
    the operations are the externals of the table (`ArrayCallees.Externals`, by kernel \
    reduction), and the program defines the C function of no operation of the table other than \
    the reads and the owned reads `getInternal`, `uget`, `getBang` and `thunkGet` \
    (`ArrayCall.readOp`, by kernel reduction of `ArrayCall.definesOps`)."

end CertiLean.Tactic.Certify.ContractModule
