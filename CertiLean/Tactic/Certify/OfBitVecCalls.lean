/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Calls

/-!
# The `ofBitVec` functions of the contract route

The call targets of the kinds whose `lean_uintN_of_nat_mk` (the C function of `UInt8.ofBitVec`,
…, `USize.ofBitVec`) the lowered file defines (`ToClight.ofBitVecUnitDefinitions`), for the
contract route: the selection, identifiers and `lean_dec` identifiers of the `ofBitVec`
functions of `Closing.ContractSelection`, the call targets and the slices of the selected kinds
(`Contract.OfBitVec.OfBitVecSlice`, the field `ofBitVec` of `Closing.ContractSelection.Slices`).

The rule: a kind is selected exactly when the lowered file defines its internal
`lean_uintN_of_nat_mk`, the unsigned `lean_uintN_of_nat` of the kind with the adapted
`lean_is_scalar` (an `OfNatNode`), and the internal `lean_dec` at the identifiers of
`DataRuntimeHeaderClight.identifiers` under `LP64ClightContext.context` (the filtered input
`Closing.Input.ofDefinedChecks` of a unit that defines `lean_dec`), and the identifiers of the
body that `lean_uintN_of_nat_mk` calls are those of the `ofNat` function and of `lean_dec`. None
is selected at the inline-closure header, as for the `ofNat` functions; with no kind selected,
the selection is the one with no `ofBitVec` function (`Bool.false`, whose slices hold by
`absurd`).
-/

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

deriving instance ToExpr for ObjectHeaderIdentifiers
deriving instance ToExpr for ProjectionHeaderClight.Identifiers
deriving instance ToExpr for InitializationHeaderClight.Identifiers
deriving instance ToExpr for CtorReleaseHeaderClight.Identifiers

/-- The identifiers of the internal `lean_dec` of the lowered file under
`LP64ClightContext.context`: the field `release` of `DataRuntimeHeaderClight.identifiers`, as
`ToClight.ofBitVecUnitDefinitions` builds them, if they resolve. -/
def ofBitVecDecIdentifiers? : Option CtorReleaseHeaderClight.Identifiers :=
  let context := LP64ClightContext.context
  match GeneratedMain.InlineHeaderClight.identifiers context,
      RuntimeHeaderClight.identifiers context with
  | .ok inlineIds, .ok initializationIds =>
    match GeneratedMain.DataRuntimeHeaderClight.identifiers context inlineIds
        initializationIds with
    | .ok ids => some ids.release
    | .error _ => none
  | _, _ => none

/-- A function `lean_uintN_of_nat_mk` that the lowered file of an evaluation defines: the kind,
the identifier and Clight function, the unsigned `ofNat` node of the kind (`OfNatNode`), the
identifiers `mkIds` of the body (`OfNatClight.mkIdentifiersOf` over the naming of
`LP64ClightContext.context`), the identifiers `decIds` of the internal `lean_dec`, and the
membership proofs over a `Closing.Input` of the function, of `lean_dec` and of the `lean_is_scalar`
of `decIds` (the lowered file). -/
structure OfBitVecNode where
  kind : Source.ScalarKind
  symbol : Clight.Ident
  function : Clight.Function
  ofNat : OfNatNode
  mkIds : OfNatClight.MkIdentifiers
  decIds : CtorReleaseHeaderClight.Identifiers
  member : Expr
  decMember : Expr
  decIsScalarMember : Expr

/-- The identifiers of the body of `lean_uintN_of_nat_mk`, quoted. -/
def quoteMkIdentifiers (mk : OfNatClight.MkIdentifiers) : Expr :=
  mkAppN (mkConst ``OfNatClight.MkIdentifiers.mk)
    #[quote mk.ofNat, quote mk.dec, quote mk.result, quote mk.temporary]

/-- The functions `lean_uintN_of_nat_mk` that the lowered file of `evaluation` defines, by kind,
with the unsigned node of `ofNatNodes` at the kind and the internal `lean_dec` of
`ofBitVecDecIdentifiers?`, at the identifiers of their bodies, with the membership proofs over
`input`; none is taken when `inline` (the inline-closure header), when the lowered file defines no
internal `lean_dec` at those identifiers, or at a kind whose body calls other identifiers. -/
def ofBitVecNodes (evaluation : Evaluation) (input : Expr) (inline : Bool)
    (ofNatNodes : List OfNatNode) : MetaM (List OfBitVecNode) := do
  if inline then return []
  let some decIds := ofBitVecDecIdentifiers? | return []
  let some (.function (.internal decFunction)) := evaluation.lowered.definitions.lookup decIds.dec
    | return []
  let some isScalar := evaluation.lowered.definitions.lookup decIds.isScalar | return []
  let mut nodes := #[]
  for kind in CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds do
    let clight := CompCert.V318.Concrete.Runtime.Contract.OfNat.clightKind kind
    let symbol := LP64ClightContext.sourceIdentifier clight.mkSymbol
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup symbol
      | continue
    let some ofNat := ofNatNodeAtSigned? ofNatNodes false kind | continue
    let mk := OfNatClight.mkIdentifiersOf clight
      (UIntHeaderClight.identifierOf LP64ClightContext.context)
    unless mk.ofNat == ofNat.symbol && mk.dec == decIds.dec do continue
    nodes := nodes.push {
      kind, symbol, function, ofNat, mkIds := mk, decIds
      member := ← loweredMember input symbol (.function (.internal function))
      decMember := ← loweredMember input decIds.dec (.function (.internal decFunction))
      decIsScalarMember := ← loweredMember input decIds.isScalar isScalar }
  return nodes.toList

/-- The node of `nodes` at the kind `kind`. -/
def ofBitVecNodeAt? (nodes : List OfBitVecNode) (kind : Source.ScalarKind) :
    Option OfBitVecNode :=
  nodes.find? fun node => node.kind.ctorIdx == kind.ctorIdx

/-- The proof of `x ≠ y` by `decide`. -/
def identifierNeProof (x y : Clight.Ident) : MetaM Expr := do
  mkDecideProof (mkNot (← mkEq (quote x) (quote y)))

/-- The proof of `x ∉ names` by `decide`. -/
def identifierNotMemProof (names : List Clight.Ident) (x : Clight.Ident) : MetaM Expr := do
  mkDecideProof (mkNot (← mkAppM ``Membership.mem
    #[← mkListLit (mkConst ``Clight.Ident) (names.map quote), quote x]))

/-- The selection of the `ofBitVec` functions (`true` at the kind of each node of `nodes`), the
identifiers of their `ofNat` slices (those of the node, `OfNatClight.sliceIdentifiers` at the
other kinds), the identifiers of their bodies (those of the node,
`Contract.OfBitVec.mkIdentifiers` at the other kinds) and of `lean_dec` (those of the nodes,
`Contract.OfBitVec.decIdentifiers` without a node), quoted, and the proof of
`∀ kind, selected kind = true → Contract.OfBitVec.OfBitVecSlice program kind (ids kind) (mk kind)
decIds`: `Contract.OfBitVec.OfBitVecSlice.mk` at each node, over the `ofNat` slice of its `ofNat`
node (`ofNatSliceProof`, with the distinct definition names `namesNodup`), its memberships, the
pointer type by `Eq.refl` and the distinctness facts by `decide`, and `Bool.false_ne_true` at the
other kinds. Without a node, the selection is `fun kind => Bool.false` with the slices by
`absurd`. -/
def ofBitVecSelection (nodes : List OfBitVecNode) (program namesNodup : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let kindType := mkConst ``Source.ScalarKind
  let sliceName := ``CompCert.V318.Concrete.Runtime.Contract.OfBitVec.OfBitVecSlice
  let decIdsE := match nodes.head? with
    | some node => quote node.decIds
    | none => mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfBitVec.decIdentifiers
  if nodes.isEmpty then
    let selectedE ← withLocalDeclD `kind kindType fun kind =>
      mkLambdaFVars #[kind] (mkConst ``Bool.false)
    let idsE ← withLocalDeclD `kind kindType fun kind =>
      mkLambdaFVars #[kind] (mkConst ``OfNatClight.sliceIdentifiers)
    let mkE := mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfBitVec.mkIdentifiers
    let slicesE ← withLocalDeclD `kind kindType fun kind => do
      withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true))
        fun chosen => do
          mkLambdaFVars #[kind, chosen] (← mkAppOptM ``absurd
            #[none, mkAppN (mkConst sliceName)
              #[program, kind, mkConst ``OfNatClight.sliceIdentifiers, mkApp mkE kind, decIdsE],
              chosen, mkConst ``Bool.false_ne_true])
    return (selectedE, idsE, mkE, decIdsE, slicesE)
  let selected ← kindCases (mkConst ``Bool) 1 fun kind =>
    pure (if (ofBitVecNodeAt? nodes kind).isSome then mkConst ``Bool.true
      else mkConst ``Bool.false)
  let ids ← kindCases (mkConst ``OfNatClight.Identifiers) 1 fun kind =>
    pure (match ofBitVecNodeAt? nodes kind with
      | some node => quoteOfNatIdentifiers node.ofNat.ids
      | none => mkConst ``OfNatClight.sliceIdentifiers)
  let mk ← kindCases (mkConst ``OfNatClight.MkIdentifiers) 1 fun kind =>
    pure (match ofBitVecNodeAt? nodes kind with
      | some node => quoteMkIdentifiers node.mkIds
      | none => mkApp (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfBitVec.mkIdentifiers)
          (quoteScalarKind kind))
  let sliceType (kind : Expr) : Expr :=
    mkAppN (mkConst sliceName)
      #[program, kind, (mkApp ids kind).headBeta, (mkApp mk kind).headBeta, decIdsE]
  let chosenType (kind : Expr) : MetaM Expr :=
    mkEq (mkApp selected kind).headBeta (mkConst ``Bool.true)
  let motive ← withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind] (← mkArrow (← chosenType kind) (sliceType kind))
  let branch (kind : Source.ScalarKind) : MetaM Expr := do
    match ofBitVecNodeAt? nodes kind with
    | some node =>
        let ofNatIds := node.ofNat.ids
        let decIds := node.decIds
        let toSlice ← ofNatSliceProof program namesNodup ofNatIds node.ofNat.isScalarMember
          node.ofNat.unboxMember
        let value := mkAppN
          (mkConst ``CompCert.V318.Concrete.Runtime.Contract.OfBitVec.OfBitVecSlice.mk)
          #[program, quoteScalarKind kind, quoteOfNatIdentifiers ofNatIds,
            quoteMkIdentifiers node.mkIds, decIdsE, toSlice, node.ofNat.member, node.decMember,
            node.decIsScalarMember,
            ← mkEqRefl
              (mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatComparison.objectPointer),
            ← identifierNeProof decIds.projection.callTemporary decIds.projection.objectParameter,
            ← identifierNeProof decIds.isScalar decIds.projection.objectParameter,
            ← identifierNotMemProof [ofNatIds.argument, node.mkIds.result] node.mkIds.ofNat,
            ← identifierNotMemProof [ofNatIds.argument, node.mkIds.result] node.mkIds.dec,
            ← identifierNeProof ofNatIds.argument node.mkIds.result]
        withLocalDeclD `chosen (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) fun h => do
          mkLambdaFVars #[h] value
    | none =>
        withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun h => do
          mkLambdaFVars #[h] (← mkAppOptM ``absurd
            #[none, sliceType (quoteScalarKind kind), h, mkConst ``Bool.false_ne_true])
  let slices ← withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind]
      (mkAppN (mkConst ``Source.ScalarKind.casesOn [0])
        (#[motive, kind] ++
          (← CompCert.V318.Concrete.Runtime.Contract.OfNat.kinds.mapM branch)))
  return (selected, ids, mk, decIdsE, slices)

/-- The names whose calls are calls of the `ofBitVec` extern of `node`: the extern
`Source.ScalarKind.ofBitVecName node.kind` and every other constant with its C function
(`Source.externNames` with that canonical name). -/
def OfBitVecNode.names (node : OfBitVecNode) : List Name :=
  Source.externNames.filter fun name => Source.canonical name == node.kind.ofBitVecName

/-- The call targets of `node` at each of its names in a module over `program` whose map
`functions` maps them to `node.function` (`definedTargets`). -/
def OfBitVecNode.targets (node : OfBitVecNode) (program functions namesNodup : Expr) :
    List Expr :=
  definedTargets node.names node.symbol node.function node.member program functions namesNodup

end CertiLean.Tactic.Certify.Calls
