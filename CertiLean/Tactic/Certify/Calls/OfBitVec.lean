/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.OfBitVec
public import CertiLean.Tactic.Certify.Calls

/-!
# The `ofBitVec` conversions of the counted route

A lowered file that declares `lean_uintN_of_nat_mk` (the C function of `UInt8.ofBitVec`, …,
`USize.ofBitVec`) defines it with the `lean_uintN_of_nat` of the kind that it calls
(`ToClight.ofBitVecUnitDefinitions`). `ofBitVecNodes` finds these functions, `ofBitVecSelection`
their kinds with the program facts of each (`Contract.OfBitVec.MkSlice.lp64`), and
`OfBitVecNode.targets` their call targets. The counted route joins them with the function map of a
module (`RouteFunctions.withConversions`). The other routes select no conversion
(`noOfBitVecSelection`).
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A function `lean_uintN_of_nat_mk` that the lowered file of an evaluation defines: the kind,
the identifier and Clight function, the unsigned `ofNat` node of the kind, whose function the body
calls, and the membership proof over a `Closing.Input` of the function. -/
structure OfBitVecNode where
  kind : Source.ScalarKind
  symbol : Clight.Ident
  function : Clight.Function
  ofNat : OfNatNode
  member : Expr

/-- The functions `lean_uintN_of_nat_mk` that the lowered file of `evaluation` defines, by kind,
with the unsigned node of `ofNatNodes` at the kind and the membership proofs over `input`; none at
a kind without such a node. -/
def ofBitVecNodes (evaluation : Evaluation) (input : Expr) (ofNatNodes : List OfNatNode) :
    MetaM (List OfBitVecNode) :=
  Contract.OfNat.kinds.filterMapM fun kind => do
    let symbol := LP64ClightContext.sourceIdentifier (Contract.OfNat.clightKind kind).mkSymbol
    let some (.function (.internal function)) := evaluation.lowered.definitions.lookup symbol
      | return none
    let some ofNat := ofNatNodeAtSigned? ofNatNodes false kind | return none
    return some { kind, symbol, function, ofNat
                  member := ← loweredMember input symbol (.function (.internal function)) }

/-- The node of `nodes` at the kind `kind`. -/
def ofBitVecNodeAt? (nodes : List OfBitVecNode) (kind : Source.ScalarKind) :
    Option OfBitVecNode :=
  nodes.find? fun node => node.kind.ctorIdx == kind.ctorIdx

/-- The selection of the conversions of `nodes` (`true` at the kind of each node) and the proof of
the premise `slices` of `RouteFunctions.withConversions` at it, over the program `program` of the
input `input` with the distinct definition names `namesNodup`: `Contract.OfBitVec.MkSlice.lp64` at
each node, over the slice of its `ofNat` node (`ofNatSliceProof`), where the kernel checks the
lookup of the `lean_uintN_of_nat` by `Eq.refl`, and `Bool.false_ne_true` at the other kinds. -/
def ofBitVecSelection (nodes : List OfBitVecNode) (input program namesNodup : Expr) :
    MetaM (Expr × Expr) := do
  let kindType := mkConst ``Source.ScalarKind
  let selectedAt (kind : Source.ScalarKind) : Expr :=
    toExpr (ofBitVecNodeAt? nodes kind).isSome
  let selected ← kindCases (mkConst ``Bool) 1 fun kind => pure (selectedAt kind)
  let sliceType (kind : Expr) : Expr :=
    mkAppN (mkConst ``Contract.OfBitVec.MkSlice)
      #[program, kind, mkApp (mkConst ``Contract.OfBitVec.lp64Identifiers) kind,
        mkApp (mkConst ``Contract.OfBitVec.lp64MkIdentifiers) kind,
        mkConst ``Contract.OfBitVec.externalDec]
  let chosenType (chosen : Expr) : MetaM Expr := mkEq chosen (mkConst ``Bool.true)
  let motive ← withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind] (← mkArrow (← chosenType (mkApp selected kind).headBeta)
      (sliceType kind))
  let branch (kind : Source.ScalarKind) : MetaM Expr := do
    let kindE := quoteScalarKind kind
    withLocalDeclD `chosen (← chosenType (selectedAt kind)) fun chosen => do
      let value ← match ofBitVecNodeAt? nodes kind with
        | some { ofNat, .. } => do
            let slice ← ofNatSliceProof program namesNodup ofNat.ids ofNat.isScalarMember
              ofNat.unboxMember
            let definition : Clight.GlobDef := .function (.internal ofNat.function)
            pure (mkAppN (mkConst ``Contract.OfBitVec.MkSlice.lp64)
              #[input, ← mkEqRefl (mkConst ``Bool.false), kindE, slice,
                ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef)
                  (quote definition))])
        | none =>
            mkAppOptM ``absurd #[none, sliceType kindE, chosen, mkConst ``Bool.false_ne_true]
      mkLambdaFVars #[chosen] value
  let slices ← withLocalDeclD `kind kindType fun kind => do
    mkLambdaFVars #[kind] (mkAppN (mkConst ``Source.ScalarKind.casesOn [0])
      (#[motive, kind] ++ (← Contract.OfNat.kinds.mapM branch)))
  return (selected, slices)

/-- The selection of no `ofBitVec` function for `Closing.ContractSelection`: the fields
`ofBitVecSelected`, `ofBitVecIds`, `ofBitVecMk` and `decIds`, and the field `ofBitVec` of its
`Closing.ContractSelection.Slices` over the program `program`, by `absurd`. -/
def noOfBitVecSelection (program : Expr) : MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let kindType := mkConst ``Source.ScalarKind
  let constant (value : Expr) : Expr := .lam `kind kindType value .default
  let selected := constant (mkConst ``Bool.false)
  let ids := constant (mkConst ``OfNatClight.sliceIdentifiers)
  let mk := mkConst ``Contract.OfBitVec.mkIdentifiers
  let decIds := mkConst ``Contract.OfBitVec.decIdentifiers
  let slices ← withLocalDeclD `kind kindType fun kind => do
    withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true)) fun chosen => do
      mkLambdaFVars #[kind, chosen] (← mkAppOptM ``absurd
        #[none, mkAppN (mkConst ``Contract.OfBitVec.OfBitVecSlice)
          #[program, kind, mkConst ``OfNatClight.sliceIdentifiers, mkApp mk kind, decIds],
          chosen, mkConst ``Bool.false_ne_true])
  return (selected, ids, mk, decIds, slices)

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
