/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Int.ArithRun
public meta import CertiLean.Contract.Rows.Nat.ArithClosing

public import CertiLean.Contract.Rows.Int.ArithClosing
public import CertiLean.Tactic.Certify.Calls

/-!
# The `Int` arithmetic calls of the contract route

A lowered unit that declares `lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul`,
`lean_int_div`, `lean_int_ediv`, `lean_int_mod` or `lean_int_emod` (the C functions of `Int.neg`,
`Int.add`, `Int.sub`, `Int.mul`, `Int.tdiv`, `Int.ediv`, `Int.tmod` and `Int.emod`, `static inline`
in `lean.h`) defines it by its Clight1 body, declares
the external `lean_int_big_neg`, `lean_int_big_add`, ... of its slow path and the external
`lean_big_int64_to_int`, and defines the adapted `lean_is_scalar`, `lean_scalar_to_int64`,
`lean_int64_to_int` and, for the division functions, `lean_scalar_to_int`
(`ToClight.intArithDefinitions`, `IntArithRun.kindDefinitions_lp64`); the LP64 header and the
inline-closure header define the rest of the slice (`NatArithRun.sliceHeaderDefinitions`). The
contract route of certify with the `Int` arithmetic
(`Closing.Input.CalleeEntryReady.intArithCallRefines_linked`, and
`Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked` at the inline-closure header)
takes a body whose holes call these functions: `intArithNode?` finds the lowered function of a
kind (`IntArithClight.Kind`) with the proof of its slice (`IntArithRun.Slice.ofInput`),
`IntArithNode.targets` gives its call targets at every name whose C function is the kind's
(`intArithNames`), and `intArithSelection` gives the list of the selected kinds with the proof
that each has its slice. The node of a remainder, `lean_int_mod` or `lean_int_emod`, which
returns its first argument itself on a zero divisor (`IntArithClight.Kind.builds`), has the
program facts of its kind (`IntArithRun.SliceCore.ofInput`): only the route with count steps
(`Closing.Input.CalleeEntryReady.countedIntArithCallRefines_linked`) selects it, with the program
facts of every selected kind (`intArithSelection` with `core`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.Header

/-- The names whose calls are calls of the C function of `kind`: the extern of its source operation
(`Int.neg`, `Int.add`, `Int.sub`, `Int.mul`, `Int.tdiv`, ..., `IntArithRun.intOp`) and every
other constant with
its C function (`Source.externNames` with that canonical name). -/
def intArithNames (kind : IntArithClight.Kind) : List Name :=
  Source.externNames.filter (Source.canonical · == (IntArithRun.intOp kind).name)

/-- The kind and actual callee of a full application of a name of `intArithNames kind`. -/
def intArithCall? : Code .impure → Option (IntArithClight.Kind × Name) :=
  arithmeticCall? IntArithClight.Kind.all fun kind => (IntArithRun.intOp kind).name

/-- Whether `code` calls a name of `intArithNames kind` (`intArithCall?`) in a `let` of its spine
or of an arm of one of its `cases` blocks, after its reference-count nodes and scalar stores (as
`callsNatArith`): the kinds of the contract route at the inline-closure
header, whose search steps the projections before such a call. -/
partial def callsIntArith (kind : IntArithClight.Kind) : Code .impure → Bool
  | .let declaration next =>
      ((intArithCall? (.let declaration next)).any (·.1 == kind)) || callsIntArith kind next
  | .cases cases => cases.alts.any fun alternative => callsIntArith kind alternative.getCode
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .sset _ _ _ _ _ next | .uset _ _ _ next =>
      callsIntArith kind next
  | _ => false

/-- The kind `kind` as an expression. -/
def quoteIntKind : IntArithClight.Kind → Expr
  | .neg => mkConst ``IntArithClight.Kind.neg
  | .binary operation => mkApp (mkConst ``IntArithClight.Kind.binary) <| match operation with
    | .add => mkConst ``IntArithClight.Operation.add
    | .sub => mkConst ``IntArithClight.Operation.sub
    | .mul => mkConst ``IntArithClight.Operation.mul
  | .division op => mkApp (mkConst ``IntArithClight.Kind.division) <| match op with
    | .tdiv => mkConst ``IntArithClight.Division.tdiv
    | .tmod => mkConst ``IntArithClight.Division.tmod
    | .ediv => mkConst ``IntArithClight.Division.ediv
    | .emod => mkConst ``IntArithClight.Division.emod

/-- The function of a kind `kind` that the lowered file of an evaluation defines at the LP64
identifier of its symbol, with the membership proof over a `Closing.Input` of the function and
the proof of `IntArithRun.Slice input.program kind` (`IntArithRun.Slice.ofInput`) for a kind whose
calls build their results, of `IntArithRun.SliceCore input.program kind`
(`IntArithRun.SliceCore.ofInput`) for a remainder. -/
structure IntArithNode where
  kind : IntArithClight.Kind
  function : Clight.Function
  member : Expr
  slice : Expr

/-- The proof of `input.filtered = false ∨ NatArithRun.headerKept input = true` over the input
`input` of `evaluation`, the premise of the slices that take the functions `lean_unbox` and
`lean_box` of the header (`NatArithRun.sliceHeaderDefinitions`, of the inline-closure header when
`inline` and of the LP64 header otherwise): the left side when `input.filtered` is `false` by
`isDefEq`, the right side when the lowered file defines none of them; `none` otherwise. The kernel
checks the side by `Eq.refl`. -/
def headerKeptProof? (evaluation : Evaluation) (input : Expr) (inline : Bool) :
    MetaM (Option Expr) := do
  let filteredE := mkApp (mkConst ``Closing.Input.filtered) input
  let unfiltered ← isDefEq filteredE (mkConst ``Bool.false)
  let kept := (NatArithRun.sliceHeaderDefinitions inline).all fun definition =>
    !Program.definesDeclaration evaluation.lowered.definitions definition
  unless unfiltered || kept do return none
  let unfilteredType ← mkEq filteredE (mkConst ``Bool.false)
  let keptType ← mkEq (mkApp (mkConst ``NatArithRun.headerKept) input) (mkConst ``Bool.true)
  return some <| if unfiltered then
      mkApp3 (mkConst ``Or.inl) unfilteredType keptType
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
    else
      mkApp3 (mkConst ``Or.inr) unfilteredType keptType
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- The function of a kind `kind` that the lowered file of `evaluation` defines, with the adapted `lean_is_scalar`,
`lean_scalar_to_int64` and `lean_int64_to_int`, `lean_scalar_to_int` when the function calls it
(`IntArithClight.Kind.callsScalarToInt`) and the externals `lean_big_int64_to_int` and of the
slow path of `kind`, with the membership and slice proofs (`IntArithNode`)
over `input`, whose distinct definition names are `namesNodup`: the slice takes the functions
`lean_unbox` and `lean_box` of the header, the inline-closure header when `inline` and the LP64
header otherwise (`NatArithRun.sliceHeaderDefinitions`), so none is taken when the input is
`filtered` and the lowered file defines one of them (`NatArithRun.headerKept`, `headerKeptProof?`).
The kernel checks the lookups of the slice by `Eq.refl`; the lookup of `lean_scalar_to_int` of a
kind that does not call it holds by `False.elim`. -/
def intArithNode? (evaluation : Evaluation) (input namesNodup : Expr) (inline : Bool)
    (kind : IntArithClight.Kind) : MetaM (Option IntArithNode) := do
  let lowered := evaluation.lowered.definitions
  let source := LP64ClightContext.sourceIdentifier
  let symbol := source kind.symbol
  let some (.function (.internal function)) := lowered.lookup symbol | return none
  let some isScalar := lowered.lookup (source NatCompareClight.isScalarName) | return none
  let some scalarToInt64 := lowered.lookup (source NatCompareClight.scalarToInt64Name)
    | return none
  let some int64ToInt := lowered.lookup (source IntArithClight.int64ToIntName) | return none
  let some bigInt64ToInt := lowered.lookup (source IntArithClight.bigInt64ToIntName)
    | return none
  let some big := lowered.lookup (source kind.bigName) | return none
  let scalarToInt? := lowered.lookup (source NatCompareClight.scalarToIntName)
  if kind.callsScalarToInt && scalarToInt?.isNone then return none
  let some keptE ← headerKeptProof? evaluation input inline | return none
  let found (definition : Clight.GlobDef) : MetaM Expr :=
    mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Clight.GlobDef) (quote definition))
  let sliceOf := mkAppN (mkConst (if kind.builds then ``IntArithRun.Slice.ofInput
      else ``IntArithRun.SliceCore.ofInput))
    #[input, quoteIntKind kind, namesNodup, ← found isScalar, ← found scalarToInt64,
      ← found int64ToInt, ← found bigInt64ToInt, ← found big, keptE]
  let scalarToIntE ← forallBoundedTelescope (← whnf (← inferType sliceOf)).bindingDomain! (some 1)
    fun calls goal => do
      let proof ← match kind.callsScalarToInt, scalarToInt? with
        | true, some definition => found definition
        | _, _ => mkFalseElim goal (mkApp (mkConst ``Bool.false_ne_true) calls[0]!)
      mkLambdaFVars calls proof
  let slice ← if kind.builds then
      pure (mkApp2 sliceOf scalarToIntE (← mkEqRefl (mkConst ``Bool.true)))
    else pure (mkApp sliceOf scalarToIntE)
  return some { kind, function, slice
                member := ← loweredMember input symbol (.function (.internal function)) }

/-- The call targets of `node` at each name of `intArithNames node.kind` in a module over
`program` whose map `functions` maps the name to `node.function` (`CallTarget`; the kernel checks
the lookup), with the distinct definition names `namesNodup` of the program. -/
def IntArithNode.targets (node : IntArithNode) (program functions namesNodup : Expr) :
    List Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote node.function))
  (intArithNames node.kind).map fun name =>
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
      #[program, functions, toExpr name,
        quote (LP64ClightContext.sourceIdentifier node.kind.symbol), quote node.function,
        lookup, node.member, namesNodup]

/-- The selection of the kinds of `nodes` with its slice proof over the input `input`, the
arguments `arithSelected` and `arithSliced` of
`Closing.Input.CalleeEntryReady.intArithCallRefines_linked`: the list of the kinds and the proof
of `∀ kind ∈ arithSelected, IntArithRun.Slice input.program kind` from the slices of the nodes
(`List.forall_mem_cons`, `List.forall_mem_nil`). With `core`, the arguments of
`Closing.Input.CalleeEntryReady.countedIntArithCallRefines_linked`: the proof of
`∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind`, from the slice of a kind whose
calls build their results (`IntArithRun.Slice.toSliceCore`) and the program facts of a
remainder. -/
def intArithSelection (input : Expr) (nodes : List IntArithNode) (core : Bool := false) :
    MetaM (Expr × Expr) := do
  let kindType := mkConst ``IntArithClight.Kind
  let sliceOf ← withLocalDeclD `kind kindType fun kind =>
    mkLambdaFVars #[kind]
      (mkApp2 (mkConst (if core then ``IntArithRun.SliceCore else ``IntArithRun.Slice))
        (mkApp (mkConst ``Closing.Input.program) input) kind)
  let sliceE (node : IntArithNode) : MetaM Expr :=
    if core && node.kind.builds then mkAppM ``IntArithRun.Slice.toSliceCore #[node.slice]
    else pure node.slice
  let rec proof : List IntArithNode → MetaM Expr
    | [] => mkAppOptM ``List.forall_mem_nil #[some kindType, some sliceOf]
    | node :: rest => do
      let restE ← mkListLit kindType (rest.map (quoteIntKind ·.kind))
      let cons ← mkAppOptM ``List.forall_mem_cons
        #[some kindType, some sliceOf, some (quoteIntKind node.kind), some restE]
      mkAppM ``Iff.mpr #[cons, ← mkAppM ``And.intro #[← sliceE node, ← proof rest]]
  return (← mkListLit kindType (nodes.map (quoteIntKind ·.kind)), ← proof nodes)

end CertiLean.Tactic.Certify.Calls
