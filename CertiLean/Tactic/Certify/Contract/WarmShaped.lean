/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Contract.HeaderWarmShapedGround
public import CertiLean.EndToEnd.Contract.HeaderWarmShapedTails
public import CertiLean.Tactic.Certify.Contract.Shaped

/-!
# Shaped bodies of the contract route that read once cells, in `certilean`

A candidate of `ContractShaped.candidate?` without self calls outside tail position whose arms also
read closed terms through their once cells (`Once.onceReadsWithin`), such as
`| .num k => k != 0` on a parameter of an inductive type with an `Int` field (Lean extracts the
literal `0` as a closed term), is certified at the warm claim of a shaped body, with or without
self calls in tail position (`tails`, `SelfTail.tailCall`). `certilean` states

* `f.certified.cells`: the once cells of the reads (`Once.cellsE`);
* `f.certified.body_ready` (`warmBodyReady`): at every entry world and entry heap the witness of
  `Shaped.tailWitnessAt` at the call targets and the once targets of the reads passes
  `BodyModule.validateCountedShapedAtWith checkObjectCases tails` with the leaf check
  `ContractLine.checkCounted [] []` under the profile `BodyProfile.headerContract`, over the call
  table `BodyModule.mk` of these targets with no ground static, over the function map
  `Closing.Input.contractTableFunctions` at no ground static and the cells (`warmFunctionsE`), by
  one kernel evaluation;
* `f.certified.refines` (`warmRefines`): for every map `value` of stored values of the IR types of
  the cells, `EndToEnd.HeaderContractWarmShapedCallRefines` at the tie of the framed ghost
  `MpzGhost.withWord entry entryHeap`, no ground static and the cells, from the warm claim
  `warmClaim tails`: `Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`
  without self calls in tail position, else
  `Closing.Input.CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked`. Both hold for
  every program, every table of cells and every stored value of their types.

The claim has the premise `OnceStatics.Warm` of the caller world (the cells hold their values)
beside those of `EndToEnd.HeaderContractShapedCallRefines`.

A candidate whose body reads ground statics (`Statics.staticReads`; the searches of the candidate
read them as `read` nodes) takes the same claim at the table `f.certified.statics` of these statics
and the closed terms their fields name (`Verdict.closedReads`), with or without once cells: the
call table `BodyModule.mk` and the function map then have these statics, and the claim has the
premise `StaticValues.PlacedAt` of the caller world too (the statics are placed at their stored
values). The claims `Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`
and `headerContractWarmShapedTailsCallRefines_linked` hold for every table of statics that passes
`Closing.Input.staticTableCheck`, which the route checks by one kernel evaluation.

At ground statics and no once cell `f.certified.refines` is the claim from the initial memory of the
program instead (`staticInitial`): `EndToEnd.HeaderWarmShapedStaticInitialRuns`, from
`EndToEnd.HeaderContractWarmShapedCallRefines.staticInitialRuns` at the warm claim, when the
kernel passes its checks of the pointer globals, the objects and the object types of the statics.
Its only premise is the shape of the arguments: the statics are placed and the counts hold at the
world of the initial memory, and the tie of the framed ghost holds at every entry world.
-/

public meta section

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify.ContractShaped

/-- The warm claim of the route for a body with self calls in tail position at `tails`:
`Closing.Input.CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked` at `tails`, else
`Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`. Both have the same
binders. -/
def warmClaim (tails : Bool) : Name :=
  if tails then ``Closing.Input.CalleeEntryReady.headerContractWarmShapedTailsCallRefines_linked
  else ``Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked

/-- The function map of the route at once reads or ground statics, `input.contractTableFunctions
links selection intIds statics cells`: the map of the contract route without the declaration, at
the ground statics `statics` and the once cells `cells`. -/
def warmFunctionsE (input links selection intIds statics cells : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``Closing.Input.contractTableFunctions)
    #[input, links, selection, intIds, statics, cells]

/-- A proof of the closed premise `∀ xs, a = b` by `Eq.refl a` at every `xs`: the kernel checks
`a` and `b` definitionally equal. -/
def reflAll (type : Expr) : MetaM Expr :=
  forallTelescope type fun binders body => do
    let some (_, lhs, _) := body.eq? | throwError "the premise {body} is not an equation"
    mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl lhs) body)

/-- The warm claim `warmClaim tails` with metavariables for its arguments before the stored values
`value` and their types `valueTyped`, and the lookup of these metavariables by binder name, of
which the input `input`, the entry readiness `entryReady`, the facts `calleeBody` of its body, the
inline-closure header, the signature `signature`, the ground statics `statics`, the once cells
`cells`, the call table `table` and the leaf check `ContractLine.checkCounted [] []` are
assigned. -/
def warmClaimArgs (tails : Bool)
    (input entryReady calleeBody signature table statics cells : Expr) :
    MetaM (Array Expr × (Name → MetaM Expr)) := do
  let claim ← inferType (mkConst (warmClaim tails))
  let names ← forallTelescope claim fun binders _ => binders.mapM (·.fvarId!.getUserName)
  unless names.size ≥ 2 && names[names.size - 2]! == `value do
    throwError "{warmClaim tails} does not end in the stored values and their types"
  let (args, _, _) ← forallMetaBoundedTelescope claim (names.size - 2)
  let arg (name : Name) : MetaM Expr := do
    let some (_, argument) := (names.zip args).find? (·.1 == name)
      | throwError "{warmClaim tails} has no argument {name}"
    return argument
  let assign (name : Name) (value : Expr) : MetaM Unit := do
    (← arg name).mvarId!.assign value
  assign `input input
  assign `ready entryReady
  assign `body calleeBody
  assign `inline (← CoveredContract.inlineE input)
  assign `signature signature
  assign `pointers statics
  assign `cells cells
  unless ← isDefEq (← arg `table) table do
    throwError "the call table is not over Closing.Input.contractTableFunctions at the ground \
      statics and the once cells"
  assign `excluded (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Name))
  assign `checked
    (mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)))
  return (args, arg)

/-- The statement and the proof of `f.certified.body_ready` of the route at once reads, with the
witness and its short form, for the input `input` with the entry readiness `entryReady`, the facts
`calleeBody` of its body, the signature `signature`, the ground statics `statics`, the once cells
`cells` and the call table `table` over `warmFunctionsE`, with self calls in tail position at
`tails`, with the call targets `targetNames` and the once targets of the closed terms
`onceNames`, of the body `code` of `f`: the premise `validated` of the warm claim at the witness of
`Shaped.tailWitnessAt objects` at the locals `objects` with a shape (searched without node checks,
at `counted = true`), proved by
`Eq.refl` at every entry world and entry heap (one kernel evaluation of
`BodyModule.validateCountedShapedAtWith checkObjectCases tails`). -/
def warmBodyReady (tails : Bool) (input entryReady calleeBody signature table statics cells : Expr)
    (targetNames : Array (Option Name)) (onceNames : Array Name) (objects : List FVarId)
    (f : Name) (code : Code .impure) : MetaM (Expr × Expr × Expr × Format) := do
  let (_, arg) ← warmClaimArgs tails input entryReady calleeBody signature table statics cells
  let validated ← arg `validated
  let pending ← instantiateMVars (← inferType validated)
  let some (witness, text) ← forallTelescope pending fun _ equation => do
      let some (_, lhs, _) := equation.eq? | throwError "the body check is not an equation"
      let arguments := lhs.getAppArgs
      let count := arguments.size
      unless count ≥ 8 do throwError "the body check has {count} arguments"
      Shaped.tailWitnessAt objects
        { profile := arguments[count - 8]!, module := arguments[count - 7]!,
          P := arguments[count - 4]!, callee := arguments[count - 3]!, targetNames, onceNames,
          checkNodes := false, counted := true } f code
    | throwError "the body has no witness of Shaped.tailWitnessAt"
  if witness.hasFVar || witness.hasMVar then throwError "the witness is not closed"
  (← arg `witness).mvarId!.assign witness
  let type ← instantiateMVars (← inferType validated)
  if type.hasMVar then throwError "the body check of the route has metavariables"
  return (type, ← reflAll type, witness, text)

/-- The statement and the proof of `f.certified.refines` of the route at once reads: for every map
`value` of stored values with the IR types of the cells `cells`,
`EndToEnd.HeaderContractWarmShapedCallRefines` at the program `program`, the shape context
`shapes` of the signature `signature`, the function `function`, the declaration `declaration` and
the body `codeE`, from the warm claim `warmClaim tails` at the links `links` with `linked`, the
selection `selection` with its slices `sliced`, the identifiers `intIds`, the call table `table`,
the witness `witness` and the theorem `bodyReady` of `warmBodyReady`, with the shape checker on the
declaration (`checkModule`), the checks of both tables and the absent result shapes by one kernel
evaluation each. -/
def warmRefines (tails : Bool) (input entryReady calleeBody links linked selection sliced intIds
    signature table statics cells witness bodyReady program shapes function declaration codeE :
    Expr) : MetaM (Expr × Expr) := do
  let (args, arg) ← warmClaimArgs tails input entryReady calleeBody signature table statics cells
  unless ← isDefEq (← arg `links) links <&&> isDefEq (← arg `selection) selection <&&>
      isDefEq (← arg `intIds) intIds do
    throwError "the links, the selection or the identifiers are not those of the call table"
  (← arg `linked).mvarId!.assign linked
  (← arg `sliced).mvarId!.assign sliced
  for name in [`moduleChecked, `primResults, `staticChecked, `cellsChecked, `staticResults,
      `cellResults, `tableStatics, `tableCells] do
    let premise ← arg name
    premise.mvarId!.assign (← reflAll (← instantiateMVars (← inferType premise)))
  (← arg `witness).mvarId!.assign witness
  (← arg `validated).mvarId!.assign bodyReady
  let value ← instantiateMVars (mkAppN (mkConst (warmClaim tails)) args)
  if value.hasMVar then throwError "the claim of the route has metavariables"
  -- The statement at the constants of the program, the shapes, the function and the declaration.
  let type ← forallTelescope (← inferType value) fun binders claim => do
    let arguments := claim.getAppArgs
    unless claim.isAppOfArity ``HeaderContractWarmShapedCallRefines 10 do
      throwError "the warm claim is not HeaderContractWarmShapedCallRefines"
    mkForallFVars binders (mkAppN claim.getAppFn
      #[arguments[0]!, program, shapes, arguments[3]!, arguments[4]!, arguments[5]!,
        arguments[6]!, function, declaration, codeE])
  return (type, value)

/-- The tables of the route in words, for `f` in the namespace `ns`: the ground statics
`f.certified.statics` when `statics`, the once cells `f.certified.cells` when `cells`. -/
def warmTablesText (ns : Name) (statics cells : Bool) : String :=
  let staticsText := s!"the ground statics `{ns ++ `statics}`"
  let cellsText := s!"the once cells `{ns ++ `cells}`"
  if statics && cells then s!"{staticsText} and {cellsText}"
  else if statics then staticsText else cellsText

/-- The documentation of `f.certified.body_ready` of the route at once reads or ground statics, for
`f` in the namespace `ns`, on the witness `witness`, with self calls in tail position at `tails`,
at the ground statics when `statics` and the once cells when `cells`. -/
def warmBodyReadyDoc (tails : Bool) (ns f : Name) (witness : Format) (statics : Bool := false)
    (cells : Bool := true) : String :=
  s!"The body `{ns ++ `code}` of `{f}`, an object `cases` with calls of comparisons of the \
    contract registry{if tails then ", self calls in tail position" else ""} and reads of \
    {warmTablesText ns statics cells}, passes at every entry world and entry heap \
    `BodyModule.validateCountedShapedAtWith checkObjectCases {tails}` with the leaf \
    check `ContractLine.checkCounted [] []` under the profile `BodyProfile.headerContract`, the \
    call table over `Closing.Input.contractTableFunctions` at \
    {if statics then "these statics" else "no ground static"} and \
    {if cells then "these cells, with their once targets" else "no once cell"}, the object-tag \
    layer `Closing.Input.headerContractObjectTagLayer` and the shape context `{ns ++ `shapes}`, \
    on the witness `{witness}` (one kernel evaluation)."

/-- The documentation of `f.certified.refines` of the route at once reads or ground statics, for `f`
in the namespace `ns`, from the warm claim `warmClaim tails`, at the ground statics when `statics`
and the once cells when `cells`. -/
def warmRefinesDoc (tails : Bool) (ns f : Name) (statics : Bool := false) (cells : Bool := true) :
    String :=
  s!"For every map of stored values{if cells then
      s!" with the IR types of the once cells `{ns ++ `cells}`" else ""}, the \
    Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure LCNF \
    body `{ns ++ `code}` of `{f}` (`EndToEnd.HeaderContractWarmShapedCallRefines`, compiler IR → C refinement under \
    the contract scope){if statics then s!" at {warmTablesText ns statics cells}" else ""}: \
    every terminating run of the body in the model of the closed calls of its declaration over \
    the primitives that read the stored values, from typed arguments with the parameter shapes \
    of `{ns ++ `shapes}`, is a `ClightCallRunAtWarm` of the function at the contract runtime \
    `EndToEnd.headerContractRuntime` of every entry world and entry heap, under the counts at \
    headroom `0`, from every caller world whose memory the ghost `MpzGhost.withWord entry \
    entryHeap` ties to the source heap{if statics then ", which places the statics at their \
    stored values (`StaticValues.PlacedAt`)" else ""}{if cells then " and whose cells hold the \
    stored values (`OnceStatics.Warm`)" else ""} \
    (`Closing.Input.CalleeEntryReady.headerContractWarmShaped{if tails then "Tails" else ""}\
    CallRefines_linked`)."

/-- The reason for no `total` of the route at the ground statics `staticsName` and the once reads
`names`, for the claim `refinesName`. -/
def warmPremise (refinesName staticsName : Name) (names : List Name) : String :=
  s!"the contract route states no total; {refinesName} has the premise that the caller world \
    places the statics {staticsName} (StaticValues.PlacedAt)" ++
    (if names.isEmpty then "" else s!" and that the once cells of \
      {", ".intercalate (names.map toString)} are warm (OnceStatics.Warm caller)")

/-- The claim of the route at ground statics and no once cell from the initial memory of the
program, and its proof, from the warm claim `warmValue : warmType` (`warmRefines`, whose conclusion
`EndToEnd.HeaderContractWarmShapedCallRefines` follows the stored values and the proof of their
types): `EndToEnd.HeaderWarmShapedStaticInitialRuns` at the recorded declarations of `input`, the
table of statics of the warm claim and the strings `strings` of its string statics, by
`EndToEnd.HeaderContractWarmShapedCallRefines.staticInitialRuns` with the names `names` of the
statics and the C names of their pointer globals, the start `MpzGhost.withWord_mpzTied` of the tie
of the framed ghost, `Eq.refl` at the table and at the kernel's three checks, and the warm claim
at every map of stored values with `List.forall_mem_nil` at the types of the empty cells. -/
def staticInitial (input : Expr) (names strings : List (Name × String))
    (warmType warmValue : Expr) : MetaM (Expr × Expr) :=
  forallTelescope warmType fun binders claim => do
    let #[value, typed] := binders | throwError "the warm claim does not take values and types"
    let arguments := claim.getAppArgs
    unless claim.isAppOfArity ``HeaderContractWarmShapedCallRefines 10 do
      throwError "the warm claim is not HeaderContractWarmShapedCallRefines"
    let nilTyped ← forallBoundedTelescope (← inferType typed) (some 2) fun entries body => do
      let #[entry, _] := entries | throwError "the types of the cells are not over a list"
      mkAppM ``List.forall_mem_nil #[← mkLambdaFVars #[entry] body]
    let refines ← mkLambdaFVars #[value] (mkApp2 warmValue value nilTyped)
    let declarations ← mkAppM ``Array.toList #[mkApp
      (mkConst ``CertiLean.EmitC.Resolve.InternalizedDeclarations.declarations)
      (mkApp (mkConst ``Recording.internalized) (mkApp (mkConst ``Closing.Input.recording) input))]
    let checked := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let table := mkApp2 (mkConst ``Eq.refl [Level.one]) (← inferType arguments[4]!) arguments[4]!
    let stringsE := toExpr strings
    let type := mkAppN (mkConst ``HeaderWarmShapedStaticInitialRuns)
      #[arguments[0]!, arguments[1]!, declarations, arguments[4]!, stringsE, arguments[2]!,
        arguments[7]!, arguments[8]!, arguments[9]!]
    let proof := mkAppN (mkConst ``HeaderContractWarmShapedCallRefines.staticInitialRuns)
      #[input, arguments[0]!, mkConst ``MpzGhost.withWord_mpzTied, arguments[2]!, toExpr names,
        arguments[4]!, table, checked, stringsE, checked, checked, arguments[7]!, arguments[8]!,
        arguments[9]!, refines]
    if proof.hasFVar || type.hasFVar then throwError "the initial claim is not closed"
    return (type, proof)

/-- The documentation of `f.certified.refines` of the route at ground statics from the initial
memory, for `f` in the namespace `ns`, with self calls in tail position at `tails`. -/
def staticInitialDoc (tails : Bool) (ns f : Name) : String :=
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of `{f}` from the initial memory of the program \
    (`EndToEnd.HeaderWarmShapedStaticInitialRuns`, compiler IR → C refinement under the contract scope): the program \
    has an initial memory in which, for some source address of each ground static of \
    `{ns ++ `statics}` and some world at its frontier, the statics are placed, their objects are \
    the uncounted string and constructor objects of the statics (`GroundValueInitialWorld`), and \
    from that world every terminating run of the body from typed arguments with the parameter \
    shapes of `{ns ++ `shapes}` is a `ClightCallRunAtWarm` of the function at the contract \
    runtime `EndToEnd.headerContractRuntime`, with the heap values of the addresses of the \
    statics as their stored values \
    (`EndToEnd.HeaderContractWarmShapedCallRefines.staticInitialRuns` at \
    `Closing.Input.CalleeEntryReady.headerContractWarmShaped{if tails then "Tails" else ""}\
    CallRefines_linked`)."

/-- The reason for no `total` of the route at the claim `refinesName` from the initial memory. -/
def staticInitialPremise (refinesName : Name) : String :=
  s!"the contract route states no total; {refinesName} states the run from the initial memory of \
    the program (HeaderWarmShapedStaticInitialRuns)"

end CertiLean.Tactic.Certify.ContractShaped
