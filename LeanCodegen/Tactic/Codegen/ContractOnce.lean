/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Once
import LeanCodegen.Tactic.Header.Contract

/-!
# The contract route at once reads, in `certify_codegen`

A body of the contract route with once reads of closed terms (`Once.onceReadsWithin`), whose holes
at those reads (`readsCell`) are no holes of the contract route, is searched with the once targets
of the reads (`Once.targetE`) over `Closing.Input.contractCellFunctions`, the function map of the
contract route without the names of the cells, under `BodyProfile.contract`
(`CalleeBodyReadyWith` at the table `f.codegen.cells`). Its claim is
`EndToEnd.ContractOnceCallRefines`, level 1 under the contract scope and the premise
`OnceStatics.Warm` of the caller world (`refinesClaim`, from
`Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked`).

`bodyReady` is the body search of the contract route, at the once targets of the reads or at no
once target.

`heapShapes` names the bodies that `ContractLine.check` takes for their constructor allocations or
persistent increments: when the contract route does not take such a body, it keeps the residual of
the body validator (G), as a body that fails `ContractLine.check` does.
-/

namespace LeanCodegen.Tactic.Codegen.ContractOnce

open Lean Meta
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- Whether a body has a `let` of a constructor with a field (`lean_alloc_ctor`) or a persistent
increment, in its spine or in an arm of one of its `cases` blocks: the nodes that
`ContractLine.check` takes and that a body passing it at no such node lacks. -/
partial def heapShapes : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .ctor info .. => !(info.size == 0 && info.usize == 0 && info.ssize == 0)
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
`intArith` those of the binary `Int` arithmetic (`EndToEnd.intArithRuntime`). It returns
the type and the proof, over `entry` and `entryHeap`, and the short form of the witness, or the
text of the error.
-/
def bodyReady (header : Bool) (inputE programE globalsE entryReadyE calleeBodyE declarations
    primitivesE functionsE codeE : Expr) (targets : List Expr) (targetNames : Array (Option Name))
    (cells? : Option (Expr × List Once.Read)) (natArith : Bool := false)
    (intArith : Bool := false) : MetaM (Except String (Expr × Expr × String)) := do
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
    withLocalDeclD `entry (mkConst ``CompCert.V318.Concrete.Runtime.BlockAllocation) fun entry =>
    withLocalDeclD `entryHeap (mkConst ``LeanCodegen.Runtime.Heap) fun entryHeap => do
      let (runtimeE, profileE) ← ContractHeader.runtimeProfileOf header inputE programE globalsE
        entry entryHeap natArith intArith
      let calleeE := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.callee)
        #[inputE, entryReadyE, calleeBodyE, programE, runtimeE,
          ← Module.sameInputE inputE programE]
      let context : Body.SearchContext :=
        { profile := profileE, module := moduleE, P := declarations, callee := calleeE,
          targetNames, checkNodes := false, onceNames }
      let (witness, holes) ← (Body.search context codeE).run #[]
      unless holes.isEmpty do
        throwError "the witness {Body.witnessFormat witness} has holes under the contract profile"
      let witnessE ← Body.witnessExpr witness
      let valid ← mkAppM ``CompCert.V318.Concrete.Runtime.BodyModule.validate
        #[profileE, moduleE, declarations, calleeE, witnessE, codeE]
      let validEq ← mkEq valid (mkConst ``Bool.true)
      let certificateE := mkApp (mkConst ``Closing.Input.programCertificate) inputE
      let projectionIdsE := (← inferType profileE).getAppArgs[2]!
      let type ← if let some (cellsE, _) := cells? then
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReadyWith
            #[certificateE, programE, runtimeE, projectionIdsE, declarations, primitivesE,
              functionsE, calleeE, mkConst ``Bool.false, staticsE, cellsE, codeE]
        else
          mkAppM ``CompCert.V318.Concrete.Runtime.CalleeBodyReady
            #[certificateE, programE, runtimeE, projectionIdsE, declarations, primitivesE,
              functionsE, calleeE, codeE]
      let goal ← mkFreshExprMVar type
      Body.applyWith goal.mvarId! ``CompCert.V318.Concrete.Runtime.BodyModule.validate_sound
        #[← mkExpectedTypeHint
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) validEq]
      let value ← instantiateMVars goal
      return .ok (← mkForallFVars #[entry, entryHeap] type,
        ← mkLambdaFVars #[entry, entryHeap] value, toString (Body.witnessFormat witness))
  catch error => return .error (← error.toMessageData.toString)

/-- The documentation of the theorem `f.codegen.body_ready` of the contract route at the once cells
`f.codegen.cells`, of the body of `f` in the namespace `ns`, with `Int.ofNat` as a call of the
lowered `lean_nat_to_int` if `natToInt`, on the witness `witness`. -/
def bodyReadyDoc (natToInt : Bool) (ns f : Name) (witness : String) : String :=
  let natToIntText := if natToInt then ", `Int.ofNat` as a call of the Clight1 `lean_nat_to_int`"
    else ""
  s!"The body `{ns ++ `code}` of `{f}` is certified over the generated callee of its declaration \
    with no ground static at the once cells `{ns ++ `cells}` (`CalleeBodyReadyWith`, not counted) \
    at every entry world and entry heap, for the runtime `EndToEnd.contractRuntime \
    {ns ++ `program}` with the contracts of the registry comparisons{natToIntText} and the \
    top-half primitives with the partial applications at the arities of the declaration, at the \
    function map without the names of the cells (`Closing.Input.contractCellFunctions`): one \
    kernel evaluation of `BodyModule.validate` under the profile `BodyProfile.contract` with the \
    once targets of the cells on the witness `{witness}` (`BodyModule.validate_sound`)."

/-- The documentation of the claim `f.codegen.refines` of the contract route at once reads, of the
declaration `declaration` of `f` in the namespace `ns`, whose body reads the closed terms `names`,
with `Int.ofNat` calls if `natToInt`. -/
def refinesDoc (natToInt : Bool) (ns f declaration : Name) (names : List Name) : String :=
  let included := if natToInt then ", `Int.ofNat` included" else ""
  let allocates := if natToInt then
      "; the call of `lean_nat_to_int` may allocate an MPZ object (`lean_big_size_t_to_int`)"
    else ""
  s!"The Clight function `{ns ++ `function}` of the program `{ns ++ `program}` refines the impure \
    LCNF body `{ns ++ `code}` of the declaration `{declaration}` of `{f}` with its calls closed \
    under the contracts{included}, over the once statics of the cells `{ns ++ `cells}` of the \
    closed terms {Once.namesText names} (`EndToEnd.ContractOnceCallRefines`, level 1 under the \
    contract scope and the premise `OnceStatics.Warm` of the caller world): at every map of names \
    to source values whose value at each of these closed terms has its IR type \
    (`GeneratedValueType`), for every entry world `entry` and entry heap `entryHeap`, every \
    terminating run of the body in the model of the top-half primitives whose calls of each \
    closed term read its value (`Primitives.withWarmCells`) gives a run of the function in \
    `clightModel {ns ++ `program} (EndToEnd.contractRuntime {ns ++ `program} entry entryHeap)` \
    from every caller world that extends `entry`, whose memory the ghost \
    `MpzGhost.withWord entry entryHeap` ties to the source heap of the caller (`MpzTied`) and \
    whose once cells of these closed terms are filled with slots that hold target values related \
    to their values (`OnceStatics.Warm`), to such a world{allocates} \
    (`Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked`). The ghost's word reading \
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

/--
The claim of the contract route at once reads and its proof: for every map `value` from names to
source values and every proof `typed` that the value of each cell of `cellsE` has the IR type of
the cell (`GeneratedValueType`),
`EndToEnd.ContractOnceCallRefines programE (OnceStatics.mk [(c, cell), ...] value) functionE
declarationE codeE`, by `Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked` from the
entry facts `entryReadyE` and body facts `bodyE` of the input `inputE`, the links `linksE` with
their proof `linkedE`, the selection arguments `selectionArgs` of the contract route (the
selection, its slices, the selection of `lean_nat_to_int`, its identifiers and its slice) and the
theorem `bodyReadyE` of the body at `cellsE`, with the premises on the names of the table by the
kernel's check `Closing.Input.onceCellsCheck` and `ContractLine.check []` by `Eq.refl true`.
-/
def refinesClaim (inputE entryReadyE bodyE linksE linkedE : Expr) (selectionArgs : Array Expr)
    (bodyReadyE cellsE programE functionE declarationE codeE : Expr) : MetaM (Expr × Expr) := do
  let checkedType ← mkEq (mkApp2 (mkConst ``Closing.Input.onceCellsCheck) inputE cellsE)
    (mkConst ``Bool.true)
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let checked ← mkExpectedTypeHint refl checkedType
  let facts := mkApp3 (mkConst ``Closing.Input.of_onceCellsCheck) inputE cellsE checked
  let notOwn ← mkAppM ``And.left #[facts]
  let externs ← mkAppM ``And.right #[facts]
  let partialE := mkAppN
    (mkConst ``Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked)
    (#[inputE, entryReadyE, bodyE, linksE, linkedE] ++ selectionArgs ++
      #[cellsE, notOwn, externs, bodyReadyE, mkApp (mkConst ``List.nil [0]) (mkConst ``Lean.Name),
        refl])
  let valueType ← mkArrow (mkConst ``Name) (mkConst ``LeanCodegen.Runtime.Value)
  withLocalDeclD `value valueType fun value => do
    let typedType := (← whnfR (← Meta.instantiateForall (← inferType partialE) #[value]))
      |>.bindingDomain!
    withLocalDeclD `typed typedType fun typed => do
      let conclusion ← Meta.instantiateForall (← inferType partialE) #[value, typed]
      let type := mkAppN (mkConst ``ContractOnceCallRefines)
        #[programE, conclusion.getAppArgs[1]!, functionE, declarationE, codeE]
      return (← mkForallFVars #[value, typed] type,
        ← mkLambdaFVars #[value, typed] (mkApp2 partialE value typed))

end LeanCodegen.Tactic.Codegen.ContractOnce
