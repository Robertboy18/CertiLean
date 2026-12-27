/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.HeaderCountedShapedNonTail
public import CertiLean.EndToEnd.Closing.ContractTyped
public import CertiLean.Tactic.Certify.Covered.Contract
public import CertiLean.Tactic.Certify.Shaped

/-!
# Counted self tail bodies with object `cases` and contract calls, in `certilean`

A body with a self call in tail position and an object `cases`, after object projections, on a
parameter of a recursive inductive type, whose arms call comparisons of the contract registry
(`CallResultType.contractNames`), read object fields, increment and call the declaration itself in
tail position, is a candidate of the contract route at the inline-closure header (`candidate`,
decided on the evaluation under `Config.lp64`): `Shaped.tailCandidate?` takes it with the
comparisons as call targets (`comparisonNames`) and not without them, and its arms pass the leaf
check `ContractLine.checkCounted [] []` (`leaves`). Another parameter that the body has a `cases`
on with the same constructors (two lists compared element by element) has the tree shape too, and
an arm's `cases` on it has its own nodes in the witness. A body with such a `cases` on a parameter
of any inductive type and no self call in tail position is a candidate too: the validators of the
other contract routes take a `cases` only on a byte. So is a body without a self call in tail
position whose object `cases` are all on object fields of one parameter, such as the fields of a
structure (`fieldsCandidate?`): that parameter has the fields shape (`ObjectShape.fields`), whose
reads at those positions have the constructor shapes of their types. `certilean` evaluates
it under `Config.lp64InlineClosure` and states

* `f.certified.shapes`: the tree shape of `Shaped.Candidate.trees`, or the shapes of
  `Shaped.Candidate.objectShapes` (`shapesE`);
* `f.certified.body_ready` (`bodyReady`): at every entry world and entry heap the witness of
  `Shaped.tailWitnessAt` at the call targets of the contract table passes
  `BodyModule.validateCountedShapedWith true` with that leaf check under
  `BodyProfile.headerContract`, by one kernel evaluation;
* `f.certified.refines` (`refines`): `EndToEnd.HeaderContractShapedCallRefines`, from
  `Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked`, which holds for all
  programs;
* for a candidate with the tree shape or the shape `ObjectShape.treeAt` (`treeParameters?`,
  `typedClaim?`): `f.certified.table`, `f.certified.types`, `f.certified.table_constructors_<i>`,
  `f.certified.types_covers` and `f.certified.typed`, `EndToEnd.HeaderContractTypedCallRefines`,
  the claim from the types of the arguments (`HeaderContractShapedCallRefines.typed`).

A self tail body whose increments and decrements are all persistent and that also calls the
declaration outside tail position, such as `| x :: xs => bif x < 5 then () :: f xs else f xs` over a
borrowed list, is a candidate too when the search with the declaration's own name as the first call
target, then the comparisons, leaves holes only at its self calls in tail position
(`Shaped.Candidate.selfCalls`): the call outside tail position is a `call` of the declaration's own
function, the call table has the target of the declaration first, over the function map
`Closing.Input.contractModuleFunctions` of the module of the input alone (`memberFunctionsE`), and
`f.certified.refines` comes from
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member`, which holds for all
programs as well. So is a body without a self call in tail position that calls the declaration
outside it, such as `| x :: xs => bif x < 5 then () :: f xs else []`, when that search leaves no
hole.
-/

public meta section

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ObjectShape ConstructorLayout TypeTable TableContext)

namespace CertiLean.Tactic.Certify.ContractShaped

/-- The call targets of the search of a candidate: the constants of `Source.externNames` whose
canonical name (`Source.canonical`) is a comparison of the contract registry
(`CallResultType.contractNames`), the names of `Calls.ContractNode.names`. -/
def comparisonNames : Array (Option Name) :=
  (Source.externNames.filter fun name =>
    CallResultType.contractNames.contains (Source.canonical name)).toArray.map some

/-- Whether the arms of the object `cases` of a body, after object projections
(`Shaped.leadingReads?`), pass the leaf check `ContractLine.checkCounted [] []` of the route, or,
for an arm with object projections and then a `cases` on one of its reads or on one of the locals
`objects`, whose arms do, as `Shaped.tailWitnessAt objects` reads the body. -/
partial def leaves (objects : List FVarId) (code : Code .impure) : Bool :=
  match Shaped.leadingReads? code with
  | some (_, cases) => cases.alts.all fun alternative =>
      let arm := alternative.getCode
      match Shaped.leadingReads? arm with
      | some (reads, inner) =>
          if reads.any (·.fvarId == inner.discr) || objects.contains inner.discr then
            leaves objects arm
          else ContractLine.checkCounted [] [] arm
      | none => ContractLine.checkCounted [] [] arm
  | none => false

/-- The `cases` of a body, after its `let`, `inc` and `dec` nodes and in the arms of its `cases`. -/
partial def allCases : Code .impure → List (Cases .impure)
  | .let _ next | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => allCases next
  | .cases cases => cases :: cases.alts.toList.flatMap (allCases ·.getCode)
  | _ => []

/-- The object projections `let y := proj[i] root` of `code` out of the local `root`, each local
with its position `i`, in the order of the body, through its `let`, `inc`, `dec` and `cases`
nodes. -/
partial def rootReads (root : FVarId) : Code .impure → List (FVarId × Nat)
  | .let declaration next =>
      match declaration.value with
      | .oproj index objectId =>
          if objectId == root then (declaration.fvarId, index) :: rootReads root next
          else rootReads root next
      | _ => rootReads root next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => rootReads root next
  | .cases cases => cases.alts.toList.flatMap (rootReads root ·.getCode)
  | _ => []

/-- The arms of a body that `leaves` checks, as `Shaped.tailWitnessAt objects` reads the body: the
arms of its object `cases` after object projections (`Shaped.leadingReads?`), where an arm with
object projections and then a `cases` on one of its reads or on one of the locals `objects` gives
its own arms in its place; `[]` for a body with another node before its first `cases`. -/
partial def leafArms (objects : List FVarId) (code : Code .impure) : List (Code .impure) :=
  match Shaped.leadingReads? code with
  | some (_, cases) => cases.alts.toList.flatMap fun alternative =>
      let arm := alternative.getCode
      match Shaped.leadingReads? arm with
      | some (reads, inner) =>
          if reads.any (·.fvarId == inner.discr) || objects.contains inner.discr then
            leafArms objects arm
          else [arm]
      | none => [arm]
  | none => []

/-- The candidate of the route for a declaration `declaration` without a self call in tail
position whose object `cases` are all on object fields of one parameter `root` of object type,
such as the fields of a structure: after object projections (`Shaped.leadingReads?`), the first
of them out of `root`, each `cases` of the body (`allCases`) is on a read `let y := proj[i] root`
(`rootReads`) and has a constructor alternative of a type with the tag function
(`Shaped.typeConstructors?`), one type at each position `i`; the shape checker accepts the
declaration (`checkModule`) under the signature that claims, at every name, the fields shape
(`ObjectShape.fields`) of those positions with the layouts of all the constructors of their types
for `root`, the constructor shape of those layouts for each such read, and no result shape; the
search of the arms (`leafArms`) without call targets leaves a hole, and with the call targets
`comparisonNames` none; and the arms pass the leaf check at those reads (`leaves`). The candidate
is counted, with `root` as `Shaped.Candidate.discriminant` and those shapes as
`Shaped.Candidate.objectShapes`; `none` otherwise. The searches read the closed terms `onceNames`
through their once cells (`Body.SearchContext.onceNames`) and the ground statics `staticNames` as
`read` nodes. -/
def fieldsCandidate? (declaration : Decl .impure) (onceNames : Array Name := #[])
    (staticNames : Array Name := #[]) : MetaM (Option Shaped.Candidate) := do
  let .code code := declaration.value | return none
  if SelfTail.tailCall declaration.name code then return none
  let some (reads, _) := Shaped.leadingReads? code | return none
  let some first := reads.head? | return none
  let .oproj _ root := first.value | return none
  let some parameter := declaration.params.find? (·.fvarId == root) | return none
  unless EmitC.Direct.isObjectType parameter.type do return none
  let rootReads := rootReads root code
  -- The positions of the reads that a `cases` is on, each with all the constructors of its type.
  let mut positions : List (Nat × List CtorInfo) := []
  for cases in allCases code do
    let some (_, index) := rootReads.find? (·.1 == cases.discr) | return none
    let some (.ctorAlt info _ _) := cases.alts.toList.find? (· matches .ctorAlt ..) | return none
    let some (.ctorInfo constructor) := (← getEnv).find? info.name | return none
    let some all ← Shaped.typeConstructors? constructor.induct | return none
    match positions.lookup index with
    | some known => unless known.map (·.name) == all.map (·.name) do return none
    | none => positions := positions ++ [(index, all)]
  let layouts (constructors : List CtorInfo) := constructors.map ConstructorLayout.ofInfo
  let readShapes := rootReads.filterMap fun (localId, index) =>
    (positions.lookup index).map fun all => (localId, ObjectShape.constructor (layouts all))
  let objectShapes := (root, ObjectShape.fields (positions.map fun (index, all) =>
    (index, layouts all))) :: readShapes
  let shapes : ShapeContext := fun localId => objectShapes.lookup localId
  unless CertiLean.Simulation.Concrete.Heap.checkModule [declaration]
      ⟨fun _ => shapes, fun _ => none⟩ do
    return none
  let objects := readShapes.map (·.1)
  let unused := mkConst ``Unit.unit
  -- The number of holes of the search of the arms at the call targets `targetNames`.
  let holes (targetNames : Array (Option Name)) : MetaM (Option Nat) := do
    let context : Body.SearchContext :=
      { profile := unused, module := unused, P := unused, callee := unused, targetNames,
        checkNodes := false, onceNames, staticNames }
    let mut count := 0
    for arm in leafArms objects code do
      let .ok armE := Quote.quoteCode arm | return none
      let (searched, _) ← (Body.search context armE).run #[]
      count := count + (searched.holes arm).length
    return some count
  unless (← holes #[]).any (· > 0) && (← holes comparisonNames) == some 0 &&
      leaves objects code do
    return none
  return some
    { discriminant := root, constructors := [], counted := true, tailCode? := some code,
      headerCalls := true, objectShapes }

/-- The candidate of the route for the declaration `declaration`: the candidate of
`Shaped.tailCandidate?` at any increments and decrements and the call targets `comparisonNames`
whose search without call targets leaves a hole other than a self call in tail position
(`Shaped.Candidate.headerCalls`), at `selfTails = false` for a body without a self call in tail
position and at `selfCalls` for a body whose increments and decrements are all persistent
(`Module.persistentCounts`) or that has no self call in tail position, with the tree shape also at
each other parameter and the locals of its recursive fields (`Module.treeLocals`) when the body has
a `cases` on one of them and all such `cases` have constructor alternatives of the constructors of
the candidate only (`allCases`), or with the shape `ObjectShape.treeAt` that shape at each such
parameter and the locals of `Module.treeAtLocals` when the shape checker accepts the declaration
(`checkModule`) with it there too, when the arms pass the leaf check at the locals of the tree shape
(`leaves`); without a candidate of `Shaped.tailCandidate?`, the candidate of `fieldsCandidate?`;
`none` otherwise. The searches read the closed terms `onceNames` through their once cells and the
ground statics `staticNames` as `read` nodes. -/
def candidate? (declaration : Decl .impure) (onceNames : Array Name := #[])
    (staticNames : Array Name := #[]) : MetaM (Option Shaped.Candidate) := do
  let .code code := declaration.value | return none
  let some candidate ← Shaped.tailCandidate? declaration (counts := false) comparisonNames
      (selfTails := SelfTail.tailCall declaration.name code)
      (selfCalls := Module.persistentCounts code || !SelfTail.tailCall declaration.name code)
      (onceNames := onceNames) (staticNames := staticNames)
    | fieldsCandidate? declaration onceNames staticNames
  -- With the shape `ObjectShape.treeAt` (`Shaped.Candidate.treeEntries`): the candidate of
  -- `fieldsCandidate?` when there is one, and the tree shape at no other parameter.
  unless candidate.treeEntries.isEmpty do
    if let some fields ← fieldsCandidate? declaration onceNames staticNames then return some fields
  let recursive := (candidate.trees.head?.map (·.2)).getD []
  let names := candidate.constructors.map (·.name)
  -- A `cases` with constructor alternatives of the candidate's constructors only.
  let ofCandidate (cases : Cases .impure) : Bool :=
    cases.alts.any (· matches .ctorAlt ..) && cases.alts.all fun
      | .ctorAlt info _ _ => names.contains info.name
      | _ => true
  -- With the shape `ObjectShape.treeAt`, the locals of `Module.treeAtLocals` of the parameter.
  let entries := candidate.treeEntries.map fun (info, positions) => (info.cidx, positions)
  let others := declaration.params.toList.filterMap fun parameter =>
    let locals := parameter.fvarId :: if candidate.treeEntries.isEmpty then
        Module.treeLocals recursive [parameter.fvarId] code
      else Module.treeAtLocals entries [(parameter.fvarId, none)] code
    let on := (allCases code).filter (locals.contains ·.discr)
    if parameter.fvarId != candidate.discriminant && !on.isEmpty && on.all ofCandidate then
      some (locals.map (·, recursive))
    else none
  -- With the shape `ObjectShape.treeAt`, the other parameters have it only when the shape checker
  -- accepts the declaration with it at their locals too.
  let others := if candidate.treeEntries.isEmpty then others else
    let locals := candidate.trees.map (·.1) ++ others.flatten.map (·.1)
    let tree : ObjectShape := .treeAt (candidate.treeEntries.map fun (info, positions) =>
      (.ofInfo info, positions)) none
    if CertiLean.Simulation.Concrete.Heap.checkModule [declaration]
        ⟨fun _ localId => if locals.contains localId then some tree else none, fun _ => none⟩ then
      others
    else []
  let candidate := { candidate with trees := candidate.trees ++ others.flatten }
  return if candidate.headerCalls && leaves (candidate.trees.map (·.1)) code then some candidate
    else none

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) has a candidate
of the route (`candidate?`): `some true` for a body with a self call in tail position, `some false`
for a body without one, `none` for no candidate; the searches read the closed terms `onceNames`
through their once cells and the ground statics `staticNames` as `read` nodes. -/
def candidate (lp64Compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (onceNames : Array Name := #[]) (staticNames : Array Name := #[]) : MetaM (Option Bool) := do
  let some (.ok evaluation) := lp64Compiled? | return none
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return none
  let .code code := definition.declaration.value | return none
  return (← candidate? definition.declaration onceNames staticNames).map fun _ =>
    SelfTail.tailCall f code

/-- The list of the layouts `layouts`, as `Module.layoutsE` gives it for constructors. -/
def layoutListE (layouts : List ConstructorLayout) : MetaM Expr :=
  mkListLit (mkConst ``ConstructorLayout) (layouts.map fun layout =>
    mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit layout.tag) (mkNatLit layout.objectFields)
      (mkNatLit layout.usizeFields) (mkNatLit layout.scalarBytes))

/-- The expression of the shape `shape`. -/
def objectShapeE : ObjectShape → MetaM Expr
  | .live => return mkConst ``ObjectShape.live
  | .constructor layouts => return mkApp (mkConst ``ObjectShape.constructor) (← layoutListE layouts)
  | .tree layouts recursive =>
      return mkApp2 (mkConst ``ObjectShape.tree) (← layoutListE layouts)
        (← mkListLit (mkConst ``Nat) (recursive.map mkNatLit))
  | .fields positions => do
      let layoutsType := mkApp (mkConst ``List [.zero]) (mkConst ``ConstructorLayout)
      let entries ← positions.mapM fun (index, layouts) => do
        return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) layoutsType
          (mkNatLit index) (← layoutListE layouts)
      return mkApp (mkConst ``ObjectShape.fields) (← mkListLit
        (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) layoutsType) entries)
  | .treeAt entries tag => do
      let positionsType := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
      let pairs ← entries.mapM fun (layout, positions) => do
        return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``ConstructorLayout)
          positionsType
          (mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit layout.tag)
            (mkNatLit layout.objectFields) (mkNatLit layout.usizeFields)
            (mkNatLit layout.scalarBytes))
          (← mkListLit (mkConst ``Nat) (positions.map mkNatLit))
      let tagE := match tag with
        | some expected =>
            mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Nat) (mkNatLit expected)
        | none => mkApp (mkConst ``Option.none [.zero]) (mkConst ``Nat)
      return mkApp2 (mkConst ``ObjectShape.treeAt) (← mkListLit
        (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``ConstructorLayout) positionsType)
          pairs) tagE
  | .typed table type => do
      let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat)
      let childrenType := mkApp (mkConst ``List [.zero]) pairType
      let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``ConstructorLayout)
        childrenType
      let types ← table.mapM fun entries => do
        mkListLit entryType (← entries.mapM fun (layout, children) => do
          return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``ConstructorLayout)
            childrenType
            (mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit layout.tag)
              (mkNatLit layout.objectFields) (mkNatLit layout.usizeFields)
              (mkNatLit layout.scalarBytes))
            (← mkListLit pairType (children.map fun (index, child) =>
              mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat)
                (mkNatLit index) (mkNatLit child))))
      return mkApp2 (mkConst ``ObjectShape.typed)
        (← mkListLit (mkApp (mkConst ``List [.zero]) entryType) types) (mkNatLit type)

/-- The shape context of the route for the candidate `candidate`: each local of
`Shaped.Candidate.objectShapes` has its shape there, when that list is not empty; otherwise each
local of `Shaped.Candidate.trees` has the tree shape (`ObjectShape.tree`) with the layouts of the
constructors of the candidate and its recursive positions; no other local has a shape. -/
def shapesE (candidate : Shaped.Candidate) : MetaM Expr := do
  unless candidate.objectShapes.isEmpty do
    return ← Module.shapeContextE (← candidate.objectShapes.mapM fun (localId, shape) => do
      return (localId, ← objectShapeE shape))
  unless candidate.treeEntries.isEmpty do
    let shape ← Module.treeAtShapeE candidate.treeEntries
    return ← Module.shapeContextE (candidate.trees.map fun (localId, _) => (localId, shape))
  let layouts ← Module.layoutsE candidate.constructors
  Module.shapeContextE (← candidate.trees.mapM fun (localId, recursive) => do
    return (localId, mkApp2 (mkConst ``ObjectShape.tree) layouts
      (← mkListLit (mkConst ``Nat) (recursive.map mkNatLit))))

/-- The function map of the route, `input.contractCellFunctions links selection intSelected intIds
(fun _ => none) []`: the map of the contract route (`Closing.Input.contractFunctionsTied`) without
the declaration, no further map and no once cell. -/
def functionsE (input links selection intSelected intIds : Expr) : MetaM Expr := do
  let functions := mkConst ``Closing.Input.contractCellFunctions
  -- The type of a once cell: the element type of the list of cells.
  let cellType ← forallTelescope (← inferType functions) fun binders _ => do
    let some cells := binders[6]? | throwError "contractCellFunctions takes no once cells"
    return (← inferType cells).appArg!
  return mkAppN functions #[input, links, selection, intSelected, intIds,
    mkLambda `_ .default (mkConst ``Name)
      (mkApp (mkConst ``Option.none [.zero]) (mkConst ``CompCert.V318.Clight.Function)),
    mkApp (mkConst ``List.nil [.zero]) cellType]

/-- The function map of the route for a candidate with self calls outside tail position
(`Shaped.Candidate.selfCalls`), `input.contractModuleFunctions [input] links selection intSelected
intIds`: the Clight function of the input at the declaration's name, else the map of the contract
route (`Closing.Input.contractFunctionsTied`). -/
def memberFunctionsE (input links selection intSelected intIds : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``Closing.Input.contractModuleFunctions)
    #[input, ← mkListLit (mkConst ``Closing.Input) [input], links, selection, intSelected, intIds]

/-- Whether the call table `table`, a `BodyModule.ofTargets`, is over the function map of
`memberFunctionsE`. -/
def memberTable (table : Expr) : Bool :=
  (table.getAppArgs[1]?.map (·.getAppFn.isConstOf ``Closing.Input.contractModuleFunctions)).getD
    false

/-- The claim of the route at the call table `table`:
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member` over the function map of
`memberFunctionsE` (`memberTable`), else
`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked`. Both take the same 17
arguments, of which only the call table differs in type. -/
def claimName (table : Expr) : Name :=
  if memberTable table then ``Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_member
  else ``Closing.Input.CalleeEntryReady.headerContractShapedCallRefines_linked

/-- The type `ShapeContext` of `shapesE`. -/
def shapesType : Expr := mkConst ``ShapeContext

/-- The signature that claims the shape context `shapes` at every name and no result shape. -/
def signatureE (shapes : Expr) : MetaM Expr :=
  withLocalDeclD `name (mkConst ``Name) fun name => do
    return mkApp2 (mkConst ``ShapeSignature.mk) (← mkLambdaFVars #[name] shapes)
      (← mkLambdaFVars #[name] (mkApp (mkConst ``Option.none [.zero]) (mkConst ``ObjectShape)))

/-- The claim of the route at the call table `table` (`claimName`) with metavariables for its 17
arguments, of which the input `input`, the entry readiness `entryReady`, the facts `calleeBody` of
its body, the inline-closure header, the signature `signature`, the call table `table` over
`Closing.Input.contractCellFunctions` without once cells or over the map of `memberFunctionsE` and
the leaf check `ContractLine.checkCounted [] []` are assigned. -/
def claimArgs (input entryReady calleeBody signature table : Expr) : MetaM (Array Expr) := do
  let claim ← inferType (mkConst (claimName table))
  let (args, _, _) ← forallMetaTelescope claim
  unless args.size == 17 do
    throwError "{claimName table} has {args.size} arguments, not 17"
  args[0]!.mvarId!.assign input
  args[1]!.mvarId!.assign entryReady
  args[2]!.mvarId!.assign calleeBody
  args[3]!.mvarId!.assign (← CoveredContract.inlineE input)
  args[9]!.mvarId!.assign signature
  unless ← isDefEq args[12]! table do
    throwError "the call table is not over Closing.Input.contractCellFunctions without once cells \
      or over the function map of the module of the input alone"
  args[13]!.mvarId!.assign (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Name))
  args[14]!.mvarId!.assign
    (mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)))
  return args

/-- The statement and the proof of `f.certified.body_ready` of the route, with the witness and its
short form, for the input `input` with the entry readiness `entryReady`, the facts `calleeBody` of
its body, the signature `signature` and the call table `table` over
`Closing.Input.contractCellFunctions` without once cells or over the map of `memberFunctionsE`, at
the call targets `targetNames` of the table, of the body `code` of `f`: the premise `validated` of
the claim of the route (`claimName`) at the witness of
`Shaped.tailWitnessAt objects` at the locals `objects` of the tree shape (searched without node
checks, at `counted = true`), proved by `Eq.refl true` at every entry world and entry heap (one
kernel evaluation of `BodyModule.validateCountedShapedWith true`). -/
def bodyReady (input entryReady calleeBody signature table : Expr)
    (targetNames : Array (Option Name)) (objects : List FVarId) (f : Name) (code : Code .impure) :
    MetaM (Expr × Expr × Expr × Format) := do
  let args ← claimArgs input entryReady calleeBody signature table
  let pending ← instantiateMVars (← inferType args[16]!)
  let some (witness, text) ← forallTelescope pending fun _ equation => do
      let some (_, lhs, _) := equation.eq? | throwError "the body check is not an equation"
      let arguments := lhs.getAppArgs
      let count := arguments.size
      unless count ≥ 8 do throwError "the body check has {count} arguments"
      Shaped.tailWitnessAt objects
        { profile := arguments[count - 8]!, module := arguments[count - 7]!,
          P := arguments[count - 4]!, callee := arguments[count - 3]!, targetNames,
          checkNodes := false, counted := true } f code
    | throwError "the body has no witness of Shaped.tailWitnessAt"
  if witness.hasFVar || witness.hasMVar then throwError "the witness is not closed"
  args[15]!.mvarId!.assign witness
  let type ← instantiateMVars (← inferType args[16]!)
  if type.hasMVar then throwError "the body check of the route has metavariables"
  let value ← forallTelescope type fun xs equation => do
    mkLambdaFVars xs (← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) equation)
  return (type, value, witness, text)

/-- The statement and the proof of `f.certified.refines` of the route:
`EndToEnd.HeaderContractShapedCallRefines program shapes function declaration code` at the shape
context `shapes` of the signature `signature`, from the claim of the route at the call table
(`claimName`) at the links `links` with
`linked`, the selection `selection` with its slices `sliced`, the identifiers `intIds`, the call
table `table`, the witness `witness` and the theorem `bodyReady` of `bodyReady`, with no result
shape of the modeled externs by reduction and the shape checker on the declaration (`checkModule`)
by one kernel evaluation. -/
def refines (input entryReady calleeBody links linked selection sliced intIds signature table
    witness bodyReady program shapes function declaration codeE : Expr) :
    MetaM (Expr × Expr) := do
  let args ← claimArgs input entryReady calleeBody signature table
  unless ← isDefEq args[4]! links <&&> isDefEq args[6]! selection <&&> isDefEq args[8]! intIds do
    throwError "the links, the selection or the identifiers are not those of the call table"
  args[5]!.mvarId!.assign linked
  args[7]!.mvarId!.assign sliced
  args[10]!.mvarId!.assign (← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (← instantiateMVars (← inferType args[10]!)))
  args[11]!.mvarId!.assign (← forallTelescope (← instantiateMVars (← inferType args[11]!))
    fun binders body => do
      let some (_, lhs, _) := body.eq? | throwError "unexpected premise {body}"
      mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl lhs) body))
  args[15]!.mvarId!.assign witness
  args[16]!.mvarId!.assign bodyReady
  let value ← instantiateMVars
    (mkAppN (mkConst (claimName table)) args)
  if value.hasMVar then throwError "the claim of the route has metavariables"
  return (mkAppN (mkConst ``HeaderContractShapedCallRefines)
    #[program, shapes, function, declaration, codeE], value)

/-- The documentation of `f.certified.shapes` of the route for the candidate `candidate` of `f`. -/
def shapesDoc (f : Name) (candidate : Shaped.Candidate) : String :=
  if !candidate.objectShapes.isEmpty then
    s!"The shape context of the contract route for the body of `{f}` with object `cases` on \
      object fields of a parameter: the local {candidate.discriminant.name} has the fields shape \
      (`ObjectShape.fields`) and the locals \
      {(candidate.objectShapes.drop 1).map (·.1.name)} the constructor shapes \
      (`ObjectShape.constructor`) of the types of those fields; no other local has a shape."
  else
    s!"The shape context of the contract route for the counted self tail body of `{f}`: the \
      locals {candidate.trees.map (·.1.name)} have the tree shape (`ObjectShape.tree`) with the \
      layouts of the constructors {candidate.constructors.map (·.name)} and the recursive \
      positions {(candidate.trees.head?.map (·.2)).getD []}; no other local has a shape."

/-- The documentation of `f.certified.body_ready` of the route, for `f` in the namespace `ns`, on
the witness `witness`, with self calls outside tail position at `selfCalls`. -/
def bodyReadyDoc (ns f : Name) (witness : Format) (selfCalls : Bool := false) : String :=
  let calls := if selfCalls then
      "self calls in tail position and calls of itself outside tail position"
    else "any self calls in tail position"
  let table := if selfCalls then
      "over `Closing.Input.contractModuleFunctions` of the module of the input alone"
    else "over `Closing.Input.contractCellFunctions` without once cells"
  s!"The body `{ns ++ `code}` of `{f}`, an object `cases` with calls of comparisons of the \
    contract registry and {calls}, passes at every entry world and entry \
    heap \
    `BodyModule.validateCountedShapedWith true` with the leaf check \
    `ContractLine.checkCounted [] []` under the profile `BodyProfile.headerContract`, the call \
    table {table}, the object-tag layer \
    `Closing.Input.headerContractObjectTagLayer` and the shape context `{ns ++ `shapes}`, on the \
    witness `{witness}` (one kernel evaluation)."

/-- The documentation of `f.certified.refines` of the route, for `f` in the namespace `ns`, with
self calls outside tail position at `selfCalls`. -/
def refinesDoc (ns f : Name) (selfCalls : Bool := false) : String :=
  let calls := if selfCalls then
      "self calls in tail position and calls of itself outside tail position"
    else "any self calls in tail position"
  let claim := if selfCalls then "_member" else "_linked"
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of `{f}` with {calls} \
    (`EndToEnd.HeaderContractShapedCallRefines`, compiler IR → C refinement under the contract scope): every \
    terminating run of the body in the model of the closed calls of its declaration from typed \
    arguments with the parameter shapes of `{ns ++ `shapes}` is a \
    `ClightCallRunAt` of the function at the contract runtime `EndToEnd.headerContractRuntime` \
    of every entry world and entry heap, under the counts at headroom `0` and from every caller \
    world whose memory the ghost `MpzGhost.withWord entry entryHeap` ties to the source heap \
    (`Closing.Input.CalleeEntryReady.headerContractShapedCallRefines{claim}`)."

/-- The inductive type of the parameters with a shape of the candidate `candidate` with the tree
shape or the shape `ObjectShape.treeAt`: the type of its `cases` with a default alternative, else
the type of the first constructor of the candidate or of `Shaped.Candidate.treeEntries`; `none` for
a candidate with the fields shape (`Shaped.Candidate.objectShapes`). -/
def treeType? (candidate : Shaped.Candidate) : MetaM (Option Name) := do
  unless candidate.objectShapes.isEmpty do return none
  if let some typeName := candidate.defaultType? then return some typeName
  let some first := candidate.constructors.head? <|> candidate.treeEntries.head?.map (·.1)
    | return none
  let some (.ctorInfo info) := (← getEnv).find? first.name | return none
  return some info.induct

/-- The parameters with a shape of the candidate of the route in the declaration of `f` in
`evaluation` with the tree shape or the shape `ObjectShape.treeAt` (`candidate?`), each once with
the inductive type of `treeType?`; `none` for another declaration or candidate, or when the runtime
represents that type in its own way (`Lean.Compiler.LCNF.isRuntimeBuiltinType`). -/
def treeParameters? (evaluation : Evaluation) (f : Name) :
    MetaM (Option (List (FVarId × Name))) := do
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return none
  let declaration := definition.declaration
  let some candidate ← candidate? declaration | return none
  let some typeName ← treeType? candidate | return none
  if isRuntimeBuiltinType typeName then return none
  return some <| ((candidate.trees.map (·.1)).eraseDups.filter fun localId =>
    declaration.params.any (·.fvarId == localId)).map (·, typeName)

/-- The type table of a typed claim for the inductive types `typeNames`, with the layouts of each
type: the type `i` has all the constructors of `typeNames[i]` in the order of their tags
(`Shaped.typeConstructors?`), each with the positions of its object fields of that type
(`Shaped.recursiveFieldsAt`) at the type `i`; `none` when the compiler has no layout of one of
them. -/
def tableE (typeNames : List Name) : MetaM (Option (Expr × List Expr)) := do
  let natE := mkConst ``Nat
  let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) natE natE
  let childrenType := mkApp (mkConst ``List [.zero]) pairType
  let entryType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``ConstructorLayout)
    childrenType
  let mut types : Array Expr := #[]
  let mut layouts : Array Expr := #[]
  for (typeName, type) in typeNames.zip (List.range typeNames.length) do
    let some constructors ← Shaped.typeConstructors? typeName | return none
    let some entries ← Shaped.recursiveFieldsAt typeName constructors | return none
    let entriesE ← entries.mapM fun (info, positions) => do
      return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``ConstructorLayout) childrenType
        (mkApp4 (mkConst ``ConstructorLayout.mk) (mkNatLit info.cidx) (mkNatLit info.size)
          (mkNatLit info.usize) (mkNatLit info.ssize))
        (← mkListLit pairType (positions.map fun index =>
          mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natE natE (mkNatLit index) (mkNatLit type)))
    types := types.push (← mkListLit entryType entriesE)
    layouts := layouts.push (← Module.layoutsE (entries.map (·.1)))
  return some (← mkListLit (mkApp (mkConst ``List [.zero]) entryType) types.toList,
    layouts.toList)

/-- The type table for `f` under the namespace `ns` of the inductive types `typeNames`: it adds
`ns.table`, their table (`tableE`), and for the type `i`, `ns.table_constructors_<i+1>`: its layouts
are those of all the constructors of the type, and they cover its tags
(`Shaped.constructorsCover`). Its result: the name of `ns.table` and the theorems with the kernel's
heartbeats of each; `none` when the compiler has no layout of one of the types. -/
def addTable? (hooks : Module.Hooks) (f ns : Name) (typeNames : List Name) :
    Elab.TermElabM (Option (Name × Array (Name × Nat))) := do
  let some (tableValue, layouts) ← tableE typeNames | return none
  let tableName := ns ++ `table
  hooks.addDefinition tableName (mkConst ``TypeTable) tableValue
    s!"The type table of the claims for `{f}` at the types of their arguments: the type `i` has \
      the layouts of all the constructors of the `i`-th type of {typeNames}, in the order of their \
      tags, each with the positions of its object fields of that type, which are values of the \
      type `i` again."
  let childrenType := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat))
  let mut theorems : Array (Name × Nat) := #[]
  for ((typeName, layoutsE), type) in (typeNames.zip layouts).zip (List.range typeNames.length) do
    let entriesE := mkApp2 (mkConst ``TypeTable.entries) (mkConst tableName) (mkNatLit type)
    let claimE ← mkEq (← mkAppM ``List.map
      #[mkApp2 (mkConst ``Prod.fst [.zero, .zero]) (mkConst ``ConstructorLayout) childrenType,
        entriesE]) layoutsE
    let (tagName, statement, proof) ← Shaped.constructorsCover typeName claimE layoutsE
    let constructorsName := ns ++ Name.mkSimple s!"table_constructors_{type + 1}"
    theorems := theorems.push (constructorsName,
      ← hooks.addTheorem constructorsName statement proof
        s!"The type `{type}` of `{tableName}` has the layouts of all the constructors of \
          `{typeName}`, and the tag `{tagName}.ctorIdx` of every value of `{tagName}`, with its \
          universe parameters at 0, is the tag of one of them.")
  return some (tableName, theorems)

/-- The table-typed claim for `f` under the namespace `ns`, from its claim `refinesName` at the
shape context `shapesE` and the declaration `declarationE`, at the parameters `typed`, each with
its inductive type. It adds the type table of their types, each once, with its constructors
(`addTable?`); `ns.types`, which gives each of them the index of its type; `ns.types_covers`:
`TypeTable.Covers` of them, the shape context and the parameters of the declaration is `true`, by
one kernel evaluation; and
`ns.typed`, the proof `typedOf table types covers` of the typed claim at the constants of the
table, the types and the cover, with the documentation `typedDoc typesName coversName`. Its result:
the names of `ns.typed` and `ns.types` and the theorems with the kernel's heartbeats of each;
`none`, with the environment restored, when `typed` is empty or one of them fails. -/
def tableClaim? (hooks : Module.Hooks) (f ns refinesName : Name) (shapesE declarationE : Expr)
    (typed : List (FVarId × Name)) (typedOf : Expr → Expr → Expr → Expr)
    (typedDoc : Name → Name → String) :
    Elab.TermElabM (Option (Name × Name × Array (Name × Nat))) := do
  attemptOr (limits := false) (do
    if typed.isEmpty then return none
    let typeNames := (typed.map (·.2)).eraseDups
    let some (tableName, theorems) ← addTable? hooks f ns typeNames | return none
    let typesName := ns ++ `types
    hooks.addDefinition typesName (mkConst ``TableContext)
      (← Module.shapeContextE (typed.map fun (localId, typeName) =>
        (localId, mkNatLit (typeNames.idxOf typeName))) (mkConst ``Nat))
      s!"The type indices of the typed claim for `{f}`: the parameters {typed.map (·.1.name)} \
        have the types {typed.map (·.2)} of `{tableName}`; no other local has a type."
    let parametersE ← mkAppM ``Array.toList
      #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[declarationE]]]
    let coversName := ns ++ `types_covers
    let coversType ← mkEq
      (mkApp4 (mkConst ``TypeTable.Covers) (mkConst tableName) (mkConst typesName) shapesE
        parametersE)
      (mkConst ``Bool.true)
    let covers ← hooks.addTheorem coversName coversType
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The types `{typesName}` of `{tableName}` cover the shape context of the claim \
        `{refinesName}` at the parameters of its declaration: every value of the type of a \
        parameter with a shape has that shape (`TypeTable.Covers`), by one kernel evaluation."
    let typedName := ns ++ `typed
    let typedValue := typedOf (mkConst tableName) (mkConst typesName) (mkConst coversName)
    let typedType ← instantiateMVars (← inferType typedValue)
    let typedTheorem ← hooks.addTheorem typedName typedType typedValue
      (typedDoc typesName coversName)
    return some (typedName, typesName,
      theorems ++ #[(coversName, covers), (typedName, typedTheorem)]))
    fun error => do
      claimFails (ns ++ `typed) error
      return none

/-- The typed claim for `f` under the namespace `ns`, from its claim `refinesName`,
`EndToEnd.HeaderContractShapedCallRefines`, at the parameters `typed`, each with its inductive
type (`treeParameters?`, or the parameters of the object `cases` of the join route): `tableClaim?`
at its shape context and declaration, whose `ns.typed` is `HeaderContractShapedCallRefines.typed`
of the claim. Its result: the name of `ns.typed` and the theorems with the kernel's heartbeats of
each; `none`, with the environment restored, when the claim has another form, `typed` is empty or
one of them fails. -/
def typedClaim? (hooks : Module.Hooks) (f ns refinesName : Name) (typed : List (FVarId × Name)) :
    Elab.TermElabM (Option (Name × Array (Name × Nat))) := do
  let some info := (← getEnv).find? refinesName | return none
  let refinesType := info.type.consumeMData
  unless refinesType.isAppOfArity ``HeaderContractShapedCallRefines 5 do return none
  let arguments := refinesType.getAppArgs
  let typed? ← tableClaim? hooks f ns refinesName arguments[1]! arguments[3]! typed
    (fun table types covers => mkAppN (mkConst ``HeaderContractShapedCallRefines.typed)
      (arguments ++ #[table, types, covers, mkConst refinesName]))
    fun typesName coversName =>
      s!"The typed claim of `{f}` (`EndToEnd.HeaderContractTypedCallRefines`, compiler IR → C refinement \
        under the contract scope): every terminating run of its body from arguments of the \
        parameter types, those of the parameters of `{typesName}` values of their types \
        {typed.map (·.2)} (`ParametersOfTypes`), is a `ClightCallRunAt` of its function at the \
        contract runtime of every entry world and entry heap \
        (`HeaderContractShapedCallRefines.typed` of `{refinesName}` on `{coversName}`)."
  return typed?.map fun (typedName, _, theorems) => (typedName, theorems)

end CertiLean.Tactic.Certify.ContractShaped
