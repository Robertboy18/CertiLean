/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.ArithDigits
public import CertiLean.Tactic.Certify.Once
public import CertiLean.Tactic.Rows.Contract

/-!
# The contract route at once reads, in `certilean`

A body of the contract route with once reads of closed terms (`Once.onceReadsWithin`), whose holes
at those reads (`readsCell`) are no holes of the contract route, is searched with the once targets
of the reads (`Once.targetE`) over `Closing.Input.contractCellFunctions`, the function map of the
contract route without the names of the cells, under `BodyProfile.contract`, or
`BodyProfile.intArith` with the `Int` arithmetic of `lean.h`, and at the inline-closure header
under `BodyProfile.headerContract`, or `BodyProfile.headerIntArith` with the `Int` arithmetic
(`CalleeBodyReadyWith` at the table `f.certified.cells`). Its claim is
`EndToEnd.ContractOnceCallRefines`, or `EndToEnd.IntArithOnceCallRefines` with the `Int`
arithmetic, and at the header `EndToEnd.HeaderContractOnceCallRefines`, or
`EndToEnd.HeaderIntArithOnceCallRefines` with the `Int` arithmetic, compiler IR → C refinement under the contract
scope and the premise `OnceStatics.Warm` of the caller world (`refinesClaim`, from
`Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`, or
`Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked` with the `Int` arithmetic, at
the base runtime of `baseArgs`).

`bodyReady` is the body search of the contract route, at the once targets of the reads or at no
once target.

`heapShapes` names the bodies that `ContractLine.check` takes for their constructors or
persistent increments: when the contract route does not take such a body, it keeps the residual of
the body validator (G), as a body that fails `ContractLine.check` does.
-/

public meta section

namespace CertiLean.Tactic.Certify.ContractOnce

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether a body has a `let` of a constructor (`lean_alloc_ctor`, or `lean_box` of the index of
a constructor with no field) or a persistent increment, in its spine or in an arm of one of its
`cases` blocks: the nodes that `ContractLine.check` takes and that a body passing it at no such
node lacks. -/
partial def heapShapes : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .ctor .. => true
        | _ => false) || heapShapes next
  | .inc _ _ _ persistent next _ => persistent || heapShapes next
  | .cases cases => cases.alts.any fun alternative => heapShapes alternative.getCode
  | _ => false

/-- Whether a hole of the body search is the once read of one of the reads `reads`: a `let` of a
full application, with no argument, of the closed term of a read. -/
def readsCell (reads : List Once.Read) : Code .impure → Bool
  | .let declaration _ => match declaration.value with
    | .fap name arguments => arguments.isEmpty && reads.any (·.name == name)
    | _ => false
  | _ => false

/-- Projection identifiers used by the arithmetic body and both of its claims. -/
def arithmeticIds (header : Bool) (program : Expr) : MetaM Expr := do
  if header then return (← ContractHeader.claimBaseArgs true true program)[1]!
  return mkConst ``dispatcherIds

/-- Abstract the runtime and its data layers before validation. The same proof
then serves every implementation of the arithmetic contracts and their model. -/
private def withProfile {α : Type} (uniform header : Bool) (input program globals : Expr)
    (fallback : Expr → Expr → MetaM (Expr × Expr))
    (k : Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  unless uniform do
    return ← withLocalDeclD `entry (mkConst ``BlockAllocation) fun entry =>
      withLocalDeclD `entryHeap (mkConst ``CertiLean.Runtime.Heap) fun heap => do
        let (runtime, profile) ← fallback entry heap
        k #[entry, heap] runtime profile
  let ids ← arithmeticIds header program
  withLocalDeclD `runtime (mkConst ``CompCert.V318.Concrete.Runtime.Interface) fun runtime =>
    withLocalDeclD `data (mkApp3 (mkConst ``DataRuntimeIncludes) runtime program ids) fun data => do
      let profile ← if header then
          mkAppM ``BodyProfile.headerContractOver #[input, ← mkEqRefl (mkConst ``Bool.true), globals, data]
        else
          Module.profileAtInput input (← mkAppM ``BodyProfile.contractOver #[program, globals, data])
      k #[runtime, data] runtime profile

/--
The body `codeE` certified under the profile of the contract route
(`ContractHeader.runtimeProfileOf` at `header`, moved to the filtered header at a `filtered` input)
at every entry block `entry` and entry heap `entryHeap`, over the generated callee of
the input `inputE` (`Closing.Input.CalleeEntryReady.callee` at `entryReadyE` and `calleeBodyE`),
for the program `programE`, the globals `globalsE`, the declarations `declarations` and the
primitives `primitivesE`: the witness of `Body.search` over the call targets `targets` of the
function map `functionsE`, named by position by `targetNames`, which must have no hole, and one
kernel evaluation of `BodyModule.validate` on it (`BodyModule.validate_sound`). At
`cells? = some (cellsE, reads)` the call table has no static and the once targets of the reads
`reads` (`Once.targetE`), and the theorem is `CalleeBodyReadyWith` at the table `cellsE` (not
counted); at `none` it is `CalleeBodyReady` over `BodyModule.ofTargets`. With `natArith` the
runtime and the profile are those of the Nat arithmetic (`EndToEnd.natArithRuntime`), with
`intArith` those of the binary `Int` arithmetic (`EndToEnd.intArithRuntime`), with `natAbs` those
of the calls of `Int.natAbs` (`EndToEnd.natAbsRuntime`). With `counted`
(and `cells? = none`) the search takes the count steps (`Body.SearchContext.counted`) and the
theorem is `CalleeBodyReadyAt … true` from one kernel evaluation of `BodyModule.validateAt` at
`counted = true` (`BodyModule.validateAt_sound`). With `runtimeProfile? = some runtimeProfile`
the runtime and the profile at `entry` and `entryHeap` are `runtimeProfile entry entryHeap` in
place of those of `ContractHeader.runtimeProfileOf`, and the search checks each node
(`checkNodes := true`), which the `arrayCall` nodes of a profile with the callees of the `Array`
table need. It returns
the type and proof over `entry` and `entryHeap`, or over each runtime with the data layers for plain arithmetic,
and the short form of the witness, or the
text of the error.
-/
def bodyReady (header : Bool) (inputE programE globalsE entryReadyE calleeBodyE declarations
    primitivesE functionsE codeE : Expr) (targets : List Expr) (targetNames : Array (Option Name))
    (cells? : Option (Expr × List Once.Read)) (natArith : Bool := false)
    (intArith : Bool := false) (counted : Bool := false) (natAbs : Bool := false)
    (runtimeProfile? : Option (Expr → Expr → MetaM (Expr × Expr)) := none) :
    MetaM (Except String (Expr × Expr × String)) := do
  try
    let targetsE ← mkListLit
      (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget) programE functionsE) targets
    let staticsE := mkApp (mkConst ``List.nil [.zero])
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Name)
        (mkConst ``CompCert.V318.Clight.Ident))
    let reads := (cells?.map (·.2)).getD []
    let onceTargetsE ← mkListLit
      (mkApp (mkConst ``CompCert.V318.Concrete.Runtime.OnceTarget) programE)
      (← reads.mapM (Once.targetE inputE))
    let moduleE := if cells?.isSome then
        mkApp5 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.mk) programE functionsE
          targetsE staticsE onceTargetsE
      else
        mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets) programE
          functionsE targetsE
    let onceNames := (reads.map (·.name)).toArray
    let uniform := (natArith || intArith) && !counted && !natAbs && cells?.isNone && runtimeProfile?.isNone
    let fallback := runtimeProfile?.getD fun entry heap =>
      ContractHeader.runtimeProfileOf header inputE programE globalsE entry heap natArith intArith natAbs
    withProfile uniform header inputE programE globalsE fallback fun args runtimeE profileE => do
      let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
        #[inputE, entryReadyE, calleeBodyE, programE, runtimeE,
          ← Module.sameInputE inputE programE]
      let context : Body.SearchContext :=
        { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
          targetNames, checkNodes := runtimeProfile?.isSome, onceNames, counted }
      let (witness, holes) ← (Body.search context codeE).run #[]
      unless holes.isEmpty do
        throwError "the witness {Body.witnessFormat witness} has holes under the contract profile"
      let witnessE ← Body.witnessExpr witness
      let valid ← if counted then
          mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validateAt
            #[profileE, moduleE, declarations, calleeE, mkConst ``Bool.true, witnessE, codeE]
        else
          mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validate
            #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
      let validEq ← mkEq valid (mkConst ``Bool.true)
      let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
      let projectionIdsE := (← inferType profileE).getAppArgs[2]!
      let type ← if let some (cellsE, _) := cells? then
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith
            #[certificateE, programE, runtimeE, projectionIdsE, declarations, primitivesE,
              functionsE, ← Body.joinedCallee calleeE, mkConst ``Bool.false, staticsE, cellsE,
              mkConst ``Bool.false, mkConst ``Bool.false, codeE]
        else if counted then
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyAt
            #[certificateE, programE, runtimeE, projectionIdsE, declarations, primitivesE,
              functionsE, calleeE, mkConst ``Bool.true, staticsE, codeE]
        else
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
            #[certificateE, programE, runtimeE, projectionIdsE, declarations, primitivesE,
              functionsE, calleeE, codeE]
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId! (if counted then
          ``CompCert.V318.Concrete.Runtime.BodyModule.validateAt_sound
        else ``CompCert.V318.Concrete.Runtime.BodyModule.validate_sound)
        #[← mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) validEq]
      let value ← instantiateMVars goal
      return .ok (← mkForallFVars args type,
        ← mkLambdaFVars args value, toString (Body.witnessFormat witness))
  catch error => return .error (← error.toMessageData.toString)

/-- The documentation of the theorem `f.certified.body_ready` of the contract route at the once cells
`f.certified.cells`, of the body of `f` in the namespace `ns`, with `Int.ofNat` as a call of the
lowered `lean_nat_to_int` if `natToInt`, with the `Int` arithmetic of `lean.h` if `intArith`, at
the inline-closure header if `header`, on the witness `witness`. -/
def bodyReadyDoc (natToInt : Bool) (ns f : Name) (witness : String) (intArith : Bool := false)
    (header : Bool := false) : String :=
  let natToIntText := if natToInt then ", `Int.ofNat` as a call of the Clight1 `lean_nat_to_int`"
    else ""
  let runtime := if header && intArith then "EndToEnd.headerIntArithRuntime"
    else if intArith then "EndToEnd.intArithRuntime"
    else if header then "EndToEnd.headerContractRuntime" else "EndToEnd.contractRuntime"
  let intArithText := if intArith then
      ", the `Int` arithmetic as calls of its Clight1 bodies over the contracts of \
      `Contract.IntArith.family`"
    else ""
  let profile := if header && intArith then "BodyProfile.headerIntArith"
    else if intArith then "BodyProfile.intArith"
    else if header then "BodyProfile.headerContract" else "BodyProfile.contract"
  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of its declaration \
    with no ground static at the once cells `{ns ++ `cells}` (`CalleeBodyReadyWith`, not counted) \
    at every entry world and entry heap, for the runtime `{runtime} \
    {ns ++ `program}` with the contracts of the registry comparisons{natToIntText}{intArithText} \
    and the \
    top-half primitives with the partial applications at the arities of the declaration, at the \
    function map without the names of the cells (`Closing.Input.contractCellFunctions`): one \
    kernel evaluation of `BodyModule.validate` under the profile `{profile}` with the \
    once targets of the cells on the witness `{witness}` (`BodyModule.validate_sound`)."

/-- The documentation of the claim `f.certified.refines` of the contract route at once reads, of the
declaration `declaration` of `f` in the namespace `ns`, whose body reads the closed terms `names`,
with `Int.ofNat` calls if `natToInt` and the `Int` arithmetic of `lean.h` if `intArith`, at the
inline-closure header if `header`. -/
def refinesDoc (natToInt : Bool) (ns f declaration : Name) (names : List Name)
    (intArith : Bool := false) (header : Bool := false) : String :=
  let included := (if natToInt then ", `Int.ofNat` included" else "") ++
    (if intArith then ", the `Int` arithmetic of `lean.h` included" else "")
  let allocates := (if natToInt then
      "; the call of `lean_nat_to_int` may allocate an MPZ object (`lean_big_size_t_to_int`)"
    else "") ++ (if intArith then
      "; a slow path of the `Int` arithmetic may allocate an MPZ object"
    else "")
  let (claim, runtime) := if header && intArith then
      ("EndToEnd.HeaderIntArithOnceCallRefines", "EndToEnd.headerIntArithRuntime")
    else if intArith then ("EndToEnd.IntArithOnceCallRefines", "EndToEnd.intArithRuntime")
    else if header then
      ("EndToEnd.HeaderContractOnceCallRefines", "EndToEnd.headerContractRuntime")
    else ("EndToEnd.ContractOnceCallRefines", "EndToEnd.contractRuntime")
  let proof := if intArith then
      "Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked"
    else "Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked"
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed \
    under the contracts{included}, over the once statics of the cells `{ns ++ `cells}` of the \
    closed terms {Once.namesText names} (`{claim}`, compiler IR → C refinement under the \
    contract scope and the premise `OnceStatics.Warm` of the caller world): at every map of names \
    to source values whose value at each of these closed terms has its IR type \
    (`GeneratedValueType`), for every entry world `entry` and entry heap `entryHeap`, every \
    terminating run of the body in the model of the top-half primitives whose calls of each \
    closed term read its value (`Primitives.withWarmCells`) gives a run of the function in \
    `clightModel {ns ++ `program} ({runtime} {ns ++ `program} entry entryHeap)` \
    from every caller world that extends `entry`, whose memory the ghost \
    `MpzGhost.withWord entry entryHeap` ties to the source heap of the caller (`MpzTied`) and \
    whose once cells of these closed terms are filled with slots that hold target values related \
    to their values (`OnceStatics.Warm`), to such a world{allocates} \
    (`{proof}`). The ghost's word reading \
    is a satisfiability model of the contracts, not the runtime MPZ layout \
    (`MpzGhost.withWord`)."

/-- The reason for no `total` of the contract route at once reads, for the claim `refinesName` of
a body that reads the closed terms `names`. -/
def premise (refinesName : Name) (names : List Name) : String :=
  let cells := if names.length == 1 then s!"the once cell of {names.head!} is filled and its slot \
      holds the value"
    else s!"the once cells of {", ".intercalate (names.map toString)} are filled and their slots \
      hold the values"
  s!"the contract route states no total; {refinesName} has the premise that the once cells read \
    are warm (OnceStatics.Warm caller): {cells}"

/-- The base arguments of the claims of the contract route at once reads, for the program
`programE`: the base runtime, the projection identifiers and the proof that the base runtime has
the adapted `lean_is_scalar`, at the inline-closure header if `header` (the data runtime layers
over `dispatcherBase` at the generated-main projection identifiers, `headerNatArith_isScalar`)
and otherwise at the runtime of the closed theorems (`dispatcher` at `dispatcherIds`,
`dataRuntimeIncludes_dispatcher`). -/
def baseArgs (header : Bool) (programE : Expr) : MetaM (Array Expr) := do
  let isScalar ← if header then pure (mkApp (mkConst ``headerNatArith_isScalar) programE)
    else
      mkAppM ``DataRuntimeIncludes.isScalar
        #[mkApp (mkConst ``dataRuntimeIncludes_dispatcher) programE]
  let base := (← instantiateMVars (← inferType isScalar)).appArg!
  return #[base, if header then base.appArg! else mkConst ``dispatcherIds, isScalar]

/--
The claim of the contract route at once reads and its proof: for every map `value` from names to
source values and every proof `typed` that the value of each cell of `cellsE` has the IR type of
the cell (`GeneratedValueType`), `EndToEnd.ContractOnceCallRefines programE (OnceStatics.mk
[(c, cell), ...] value) functionE declarationE codeE`, or `EndToEnd.IntArithOnceCallRefines` if
`intArith`, and at the inline-closure header if `header` `EndToEnd.HeaderContractOnceCallRefines`,
or `EndToEnd.HeaderIntArithOnceCallRefines` if `intArith`, by
`Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`, or
`Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked` if `intArith`, at the base
arguments `baseArgs header programE`, from the entry facts `entryReadyE` and body facts `bodyE` of
the input `inputE`, the links `linksE` with their proof `linkedE`, the selection arguments
`selectionArgs` of the contract route (the selection, its slices, the selection of
`lean_nat_to_int`, its identifiers and its slice, and with the `Int` arithmetic the selected kinds
and their slices) and the theorem `bodyReadyE` of the body at `cellsE`, with the premises on the
names of the table by the kernel's check `Closing.Input.onceCellsCheck` and `ContractLine.check []`
by `Eq.refl true`.
-/
def refinesClaim (inputE entryReadyE bodyE linksE linkedE : Expr) (selectionArgs : Array Expr)
    (bodyReadyE cellsE programE functionE declarationE codeE : Expr) (intArith : Bool := false)
    (header : Bool := false) : MetaM (Expr × Expr) := do
  let checkedType ← mkEq (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) inputE cellsE)
    (mkConst ``Bool.true)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let checked ← mkExpectedTypeHint refl checkedType
  let facts := mkApp3 (mkConst ``Closing.Input.of_onceCellsCheck) inputE cellsE checked
  let notOwn ← mkAppM ``And.left #[facts]
  let externs ← mkAppM ``And.right #[facts]
  let claim := if header && intArith then ``HeaderIntArithOnceCallRefines
    else if intArith then ``IntArithOnceCallRefines
    else if header then ``HeaderContractOnceCallRefines else ``ContractOnceCallRefines
  let proof := if intArith then ``Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked
    else ``Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked
  let partialE := mkAppN (mkConst proof)
    (#[inputE, entryReadyE, bodyE, linksE, linkedE] ++ (← baseArgs header programE) ++
      selectionArgs ++
      #[cellsE, notOwn, externs, bodyReadyE, mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name),
        refl])
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``CertiLean.Runtime.Value)
  withLocalDeclD `value valueType fun value => do
    let typedType := (← whnfR (← Meta.instantiateForall (← inferType partialE) #[value]))
      |>.bindingDomain!
    withLocalDeclD `typed typedType fun typed => do
      let conclusion ← Meta.instantiateForall (← inferType partialE) #[value, typed]
      -- The once statics are the fourth argument from the end of every claim.
      let arguments := conclusion.getAppArgs
      let type := mkAppN (mkConst claim)
        #[programE, arguments[arguments.size - 4]!, functionE, declarationE, codeE]
      return (← mkForallFVars #[value, typed] type,
        ← mkLambdaFVars #[value, typed] (mkApp2 partialE value typed))

/-- Whether the body of `f` in the evaluation under `Config.lp64` (`lp64Compiled?`) of the
recording `recording` is a candidate of the once route with counts at the inline-closure header
(`countedHeaderAt`): it reads closed terms through their once cells (`Once.onceReadsWithin`), reads
no ground static (`Statics.staticReads`) and projects or unboxes an object (`Module.projects`),
whose facts `BodyProfile.dispatcher` lacks. Such a body is validated with counts
(`BodyModule.validateAt` at `counted = true`) whether or not it increments a count. -/
def countedHeader (lp64Compiled? : Option (Except Evaluation.Error Evaluation))
    (recording : Recording) (f : Name) : Bool :=
  match lp64Compiled? with
  | some (.ok evaluation) =>
    (evaluation.definitions.find? (·.declaration.name == f)).any fun definition =>
      match definition.declaration.value with
      | .code code =>
        Module.projects code && (Statics.staticReads evaluation.functions code).isEmpty &&
          !(Once.onceReadsWithin recording evaluation.functions code).isEmpty
      | .extern _ => false
  | _ => false

/-- The runtime, projection identifiers, profile and generated callee of the once route with
counts at the inline-closure header, for the input `inputE` (evaluated with that header), its entry
facts `entryReadyE`, body facts `bodyE`, program `programE` and arities `globalsE`: the data
runtime layers over `EndToEnd.dispatcherBase` at the generated-main projection identifiers
(`DataRuntime`), those identifiers, `BodyProfile.headerContractOver` at that runtime
(`DataRuntimeIncludes.dataRuntime`), whose facts include the projections and the counts, and
`Closing.Input.CalleeEntryReady.callee` at that runtime. -/
def countedHeaderAt (inputE entryReadyE bodyE programE globalsE : Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let idsE ← mkProjection
    (mkConst ``CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers) `projection
  let baseE := mkConst ``EndToEnd.dispatcherBase
  let runtimeE := mkApp3 (mkConst ``DataRuntime) baseE programE idsE
  let profileE := mkAppN (mkConst ``BodyProfile.headerContractOver)
    #[inputE, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true),
      globalsE, runtimeE, mkApp3 (mkConst ``DataRuntimeIncludes.dataRuntime) baseE programE idsE]
  let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
    #[inputE, entryReadyE, bodyE, programE, runtimeE, ← Module.sameInputE inputE programE]
  return (runtimeE, idsE, profileE, calleeE)

/-- The runtime, the profile and a closing sentence of the docstring of `f.certified.body_ready` on
the once route: at the inline-closure header (`header`, `countedHeaderAt`) the data runtime over
`EndToEnd.dispatcherBase`, `BodyProfile.headerContractOver` and the projection identifiers of that
runtime; otherwise `EndToEnd.dispatcher`, `BodyProfile.dispatcher` and no sentence. -/
def onceDocAt (header : Bool) : String × String × String :=
  if header then
    ("DataRuntime EndToEnd.dispatcherBase", "BodyProfile.headerContractOver",
      " The data runtime is at the projection identifiers \
      `GeneratedMainInlineHeader.identifiers.projection`.")
  else ("EndToEnd.dispatcher", "BodyProfile.dispatcher", "")

end CertiLean.Tactic.Certify.ContractOnce
