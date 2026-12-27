/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Nat.Abs

public import CertiLean.Contract.Rows.Nat.AbsClosing
public import CertiLean.Tactic.Certify.Calls.IntArith
public import CertiLean.Tactic.Certify.Contract.Nodes

/-!
# The `Int.natAbs` calls of the contract route

A lowered unit that declares `lean_nat_abs` (the C function of `Int.natAbs`, `static inline` in
`lean.h`) defines it and the `lean_int_to_nat` that it calls by their Clight1 bodies, declares the
external `lean_big_int_to_nat` of the slow path, and defines the `lean_int_neg` and the order
`lean_int_dec_lt` of the `Int` arithmetic that it calls (`ToClight.natAbsSelected`,
`ToClight.natAbsSymbols`). The contract route with count steps takes a body whose holes call
`Int.natAbs` (`callsNatAbs`) at the LP64 header
(`Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked`), and the counted route a module
with such calls at the inline-closure header
(`Closing.Input.CalleeEntryReady.routeFunctions_natAbs`): `natAbsNode?` finds the
lowered `lean_nat_abs` with the proof of its program facts (`NatAbs.Targets.ofInput`, from the
lowered functions, the slice of the `Int` order of the selection and the slice of `lean_int_neg`),
and `NatAbsNode.targets` gives its call targets at every name whose C function is `lean_nat_abs`
(`natAbsNames`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- The names whose calls are calls of `lean_nat_abs`: `Int.natAbs` and every other constant with
its C function (`Source.externNames` with that canonical name). -/
def natAbsNames : List Name :=
  Source.externNames.filter (Source.canonical · == ``Int.natAbs)

/-- The callee of `hole` when `hole` is a `let` of a full application of a name of
`natAbsNames`. -/
def natAbsCallee? : Code .impure → Option Name
  | .let declaration _ => match declaration.value with
    | .fap name _ => if natAbsNames.contains name then some name else none
    | _ => none
  | _ => none

/-- Whether a hole of `holes` calls `Int.natAbs` (`natAbsCallee?`). -/
def callsNatAbs (holes : List (Code .impure)) : Bool :=
  holes.any (natAbsCallee? · |>.isSome)

/-- The function `lean_nat_abs` that the lowered file of an evaluation defines, with the
membership proof over a `Closing.Input` of its definition, the identifiers `compareIds` of the
slice of the `Int` order that it calls and the proof `facts` of its program facts
(`NatAbs.Targets` at `Contract.NatAbs.lp64Identifiers`, `NatArithRun.lp64InitializationIds` and
`compareIds`). -/
structure NatAbsNode where
  function : Clight.Function
  member : Expr
  compareIds : NatCompareClight.Identifiers
  facts : Expr

/-- The function `lean_nat_abs` that the lowered file of `evaluation` defines at the inline-closure
header when `inline` and at the LP64 header otherwise, with the adapted `lean_is_scalar`, the
external `lean_big_int_to_nat`, the Clight1 `lean_int_to_nat` and `lean_int_neg`, over `input`,
whose distinct definition names are `namesNodup`: the node of the order `Int.decLt` of `nodes`
(`nodeAt?`, whose compare function is the `lean_int_lt` of `Contract.NatAbs.lp64Identifiers`) and
its slice, the proof `slices` of the contract selection of `nodes` at it (`contractSelection`), the
slice of `lean_int_neg` (`intArithNode?` at `.neg`), the `lean_box` of the header
(`headerKeptProof?`), and the external `lean_inc`, the same in both headers, when the lowered file
does not define it (`Program.definesDeclaration`) give the proof of `NatAbs.Targets`
(`NatAbs.Targets.ofInput`; the kernel checks the lookups, the flag and the identifier of the order
by `Eq.refl`). -/
def natAbsNode? (evaluation : Evaluation) (input namesNodup : Expr) (inline : Bool)
    (nodes : List ContractNode) (slices : Expr) : MetaM (Option NatAbsNode) := do
  let lowered := evaluation.lowered.definitions
  let ids := CompCert.V318.Concrete.Runtime.Contract.NatAbs.lp64Identifiers
  let symbol := LP64ClightContext.sourceIdentifier NatAbsClight.symbol
  let some (.function (.internal function)) := lowered.lookup symbol | return none
  let some isScalar := lowered.lookup ids.isScalar | return none
  let some big := lowered.lookup ids.big | return none
  let some toNat := lowered.lookup ids.toNat | return none
  let some neg := lowered.lookup ids.intNeg | return none
  let some compare := nodeAt? nodes .intLt | return none
  unless compare.ids.compare == ids.intLt do return none
  let some negNode ← intArithNode? evaluation input namesNodup inline .neg | return none
  let some keptE ← headerKeptProof? evaluation input inline | return none
  let inc : Clight.Ident × Clight.GlobDef := (ids.inc, .function (.external
    (CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer.unaryExternal LP64ClightContext.context
      "lean_inc")
    [CompCert.V318.Concrete.Runtime.Contract.NatComparison.objectPointer] .void
    Clight.defaultCallingConvention))
  if Program.definesDeclaration lowered inc then return none
  let found (definition : Clight.GlobDef) : MetaM Expr :=
    mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef) (quote definition))
  let compareSlice := mkApp2 slices (quoteComparison .intLt) (← mkEqRefl (mkConst ``Bool.true))
  let facts := mkAppN (mkConst ``NatAbs.Targets.ofInput)
    #[input, quoteIdentifiers compare.ids, namesNodup, keptE,
      ← found isScalar, ← found big, ← found toNat, ← mkEqRefl (mkConst ``Bool.false),
      compareSlice, ← mkEqRefl (quote ids.intLt), negNode.slice, ← found neg]
  return some { function, compareIds := compare.ids, facts
                member := ← loweredMember input symbol (.function (.internal function)) }

/-- The call targets of `node` at each name of `natAbsNames` in a module over `program` whose map
`functions` maps the name to `node.function` (`CallTarget`; the kernel checks the lookup), with
the distinct definition names `namesNodup` of the program. -/
def NatAbsNode.targets (node : NatAbsNode) (program functions namesNodup : Expr) : List Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote node.function))
  natAbsNames.map fun name =>
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
      #[program, functions, toExpr name, quote (LP64ClightContext.sourceIdentifier
        NatAbsClight.symbol), quote node.function, lookup, node.member, namesNodup]

/-- The arguments of `Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked` after
`arithSliced`: the identifiers `Contract.NatAbs.lp64Identifiers` of `lean_nat_abs`, the
identifiers `NatArithRun.lp64InitializationIds` of the `lean_box` of the LP64 header, the
identifiers of the slice of the `Int` order and the program facts of `node`. -/
def NatAbsNode.claimArgs (node : NatAbsNode) : Array Expr :=
  #[mkConst ``CompCert.V318.Concrete.Runtime.Contract.NatAbs.lp64Identifiers,
    mkConst ``NatArithRun.lp64InitializationIds, quoteIdentifiers node.compareIds, node.facts]

end CertiLean.Tactic.Certify.Calls
