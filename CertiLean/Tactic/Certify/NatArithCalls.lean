/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Calls
import CertiLean.Tactic.Header.NatArithClosing

/-!
# The Nat arithmetic calls of the contract route

A lowered unit that declares `lean_nat_add` or `lean_nat_sub` (the C functions of `Nat.add` and
`Nat.sub`, `static inline` in `lean.h`) defines it by its Clight1 body, declares the external
`lean_nat_big_add` or `lean_nat_big_sub` of its slow path and the adapted `lean_is_scalar`
(`ToClight.natArithDefinitions`, `NatArithRun.kindDefinitions_lp64`); the LP64 header and the
inline-closure header define the rest of the slice (`NatArithRun.sliceHeaderDefinitions`). The
contract route of certify with the Nat arithmetic
(`Closing.Input.CalleeEntryReady.natArithCallRefines_linked`, and
`Closing.Input.CalleeEntryReady.natArithCallRefinesOver_linked` at the inline-closure header)
takes a body whose holes call these operations: `natArithNode?` finds the lowered function of a kind
(`NatArithClight.Kind`) with the proof of its slice (`NatArithRun.Slice.ofInput`),
`NatArithNode.targets` gives its call targets at every name whose C function is the kind's
(`natArithNames`), and `natArithSelection` gives the list of the selected kinds with the proof
that each has its slice.
-/

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- The names whose calls are calls of the C function of `kind`: the source name of its
operation (`Nat.add`, `Nat.sub`) and every other constant with its C function
(`Source.externNames` with that canonical name). -/
def natArithNames (kind : NatArithClight.Kind) : List Name :=
  Source.externNames.filter (Source.canonical · == (NatArithRun.kindOp kind).source)

/-- The kind and the callee of `hole` when `hole` is a `let` of a full application of a name of
`natArithNames kind`. A name of `natArithNames kind` is a name of `Source.externNames` whose canonical
name is the source name of the operation of `kind`, so the callee is looked up in `Source.externNames`
once and its canonical name is computed only for such a name, not every name of `natArithNames kind`
for every kind. -/
def natArithCall? : Code .impure → Option (NatArithClight.Kind × Name)
  | .let declaration _ => match declaration.value with
    | .fap name _ =>
        if Source.externNames.contains name then
          let target := Source.canonical name
          (NatArithClight.Kind.all.find? fun kind => target == (NatArithRun.kindOp kind).source).map
            (·, name)
        else none
    | _ => none
  | _ => none

/-- Whether `code` calls a name of `natArithNames kind` (`natArithCall?`) in a `let` of its spine
(through count steps and scalar setters) or of an arm of one of its `cases` blocks: the kinds of
the contract route at the inline-closure header, whose search steps the projections before such a
call. -/
partial def callsNatArith (kind : NatArithClight.Kind) : Code .impure → Bool
  | .let declaration next =>
      ((natArithCall? (.let declaration next)).any (·.1 == kind)) || callsNatArith kind next
  | .cases cases => cases.alts.any fun alternative => callsNatArith kind alternative.getCode
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .sset _ _ _ _ _ next | .uset _ _ _ next =>
      callsNatArith kind next
  | _ => false

/-- The kind `kind` as an expression. -/
def quoteKind : NatArithClight.Kind → Expr
  | .add => mkConst ``NatArithClight.Kind.add
  | .sub => mkConst ``NatArithClight.Kind.sub
  | .div => mkConst ``NatArithClight.Kind.div
  | .mod => mkConst ``NatArithClight.Kind.mod
  | .mul => mkConst ``NatArithClight.Kind.mul
  | .land => mkConst ``NatArithClight.Kind.land
  | .lor => mkConst ``NatArithClight.Kind.lor
  | .xor => mkConst ``NatArithClight.Kind.xor
  | .shiftRight => mkConst ``NatArithClight.Kind.shiftRight

/-- The function of a kind `kind` that the lowered file of an evaluation defines at the LP64
identifier of `kind.symbol`, with the membership proof over a `Closing.Input` of the function and
the proof of `NatArithRun.Slice input.program kind` (`NatArithRun.Slice.ofInput`). -/
structure NatArithNode where
  kind : NatArithClight.Kind
  function : Clight.Function
  member : Expr
  slice : Expr

/-- The function of `kind` that the lowered file of `evaluation` defines, with the adapted
`lean_is_scalar` and the external slow path of `kind`, with the membership and slice proofs over
`input`, whose distinct definition names are `namesNodup`: the slice takes the functions
`lean_unbox`, `lean_usize_to_nat`, `lean_box` and `lean_big_usize_to_nat` of the header, the
inline-closure header when `inline` and the LP64 header otherwise
(`NatArithRun.sliceHeaderDefinitions`), so none is taken when the input is `filtered` and the
lowered file defines one of them (`NatArithRun.headerKept`). The kernel checks the lookups of the
slice by `Eq.refl`. -/
def natArithNode? (evaluation : Evaluation) (input namesNodup : Expr) (inline : Bool)
    (kind : NatArithClight.Kind) : MetaM (Option NatArithNode) := do
  let lowered := evaluation.lowered.definitions
  let symbol := LP64ClightContext.sourceIdentifier kind.symbol
  let some (.function (.internal function)) := lowered.lookup symbol | return none
  let some isScalar :=
    lowered.lookup (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName)
    | return none
  let some big := lowered.lookup (LP64ClightContext.sourceIdentifier kind.bigName) | return none
  let filteredE := mkApp (mkConst ``Closing.Input.filtered) input
  let unfiltered ← isDefEq filteredE (mkConst ``Bool.false)
  let kept := (NatArithRun.sliceHeaderDefinitions inline).all fun definition =>
    !Program.definesDeclaration lowered definition
  unless unfiltered || kept do return none
  let unfilteredType ← mkEq filteredE (mkConst ``Bool.false)
  let keptType ← mkEq (mkApp (mkConst ``NatArithRun.headerKept) input) (mkConst ``Bool.true)
  let keptE := if unfiltered then
      mkApp3 (mkConst ``Or.inl) unfilteredType keptType
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    else
      mkApp3 (mkConst ``Or.inr) unfilteredType keptType
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let found (definition : Clight.GlobDef) : MetaM Expr :=
    mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef) (quote definition))
  let ofInputE := mkAppN (mkConst ``NatArithRun.Slice.ofInput)
    #[input, quoteKind kind, namesNodup, ← found isScalar, ← found big]
  -- the premise `overflowLookup`: `kind ≠ .mul` by `decide`, or for `.mul` the lookup of the
  -- external `lean_nat_overflow_mul`, which the kernel checks by `Eq.refl`
  let .forallE _ overflowType _ _ ← whnf (← inferType ofInputE) | return none
  let notMul := overflowType.appFn!.appArg!
  let lookupType := overflowType.appArg!
  let overflowE ← if kind == .mul then do
      let some overflow := lowered.lookup NatArithRun.overflowDefinition.1 | return none
      pure (mkApp3 (mkConst ``Or.inr) notMul lookupType (← found overflow))
    else
      pure (mkApp3 (mkConst ``Or.inl) notMul lookupType (← mkDecideProof notMul))
  let slice := mkApp2 ofInputE overflowE keptE
  return some { kind, function, slice
                member := ← loweredMember input symbol (.function (.internal function)) }

/-- The call targets of `node` at each name of `natArithNames node.kind` in a module over
`program` whose map `functions` maps the name to `node.function` (`CallTarget`; the kernel checks
the lookup), with the distinct definition names `namesNodup` of the program. -/
def NatArithNode.targets (node : NatArithNode) (program functions namesNodup : Expr) :
    List Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote node.function))
  (natArithNames node.kind).map fun name =>
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
      #[program, functions, toExpr name,
        quote (LP64ClightContext.sourceIdentifier node.kind.symbol), quote node.function,
        lookup, node.member, namesNodup]

/-- The selection of the kinds of `nodes` with its slice proof over the input `input`, the
arguments `natSelected` and `natSliced` of
`Closing.Input.CalleeEntryReady.natArithCallRefines_linked`: the list of the kinds and the proof
of `∀ kind ∈ natSelected, NatArithRun.Slice input.program kind` from the slices of the nodes
(`List.forall_mem_cons`, `List.forall_mem_nil`). -/
def natArithSelection (input : Expr) (nodes : List NatArithNode) : MetaM (Expr × Expr) := do
  let kindType := mkConst ``NatArithClight.Kind
  let sliceOf ← withLocalDeclD `kind kindType fun kind =>
    mkLambdaFVars #[kind]
      (mkApp2 (mkConst ``NatArithRun.Slice) (mkApp (mkConst ``Closing.Input.program) input) kind)
  let rec proof : List NatArithNode → MetaM Expr
    | [] => mkAppOptM ``List.forall_mem_nil #[some kindType, some sliceOf]
    | node :: rest => do
      let restE ← mkListLit kindType (rest.map (quoteKind ·.kind))
      let cons ← mkAppOptM ``List.forall_mem_cons
        #[some kindType, some sliceOf, some (quoteKind node.kind), some restE]
      mkAppM ``Iff.mpr #[cons, ← mkAppM ``And.intro #[node.slice, ← proof rest]]
  return (← mkListLit kindType (nodes.map (quoteKind ·.kind)), ← proof nodes)

end CertiLean.Tactic.Certify.Calls
