/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Calls
import LeanCodegen.Tactic.Header.IntArithClosing

/-!
# The binary `Int` arithmetic calls of the contract route

A lowered unit that declares `lean_int_add`, `lean_int_sub` or `lean_int_mul` (the C functions of
`Int.add`, `Int.sub` and `Int.mul`, `static inline` in `lean.h`) defines it by its Clight1 body,
declares the external `lean_int_big_add`, `lean_int_big_sub` or `lean_int_big_mul` of its slow
path, the external `lean_big_int64_to_int`, and defines the adapted `lean_is_scalar`,
`lean_scalar_to_int64` and `lean_int64_to_int` (`ToClight.intArithDefinitions`,
`IntArithRun.kindDefinitions_lp64`); the LP64 header and the inline-closure header define the rest
of the slice (`NatArithRun.sliceHeaderDefinitions`). The contract route of certify with the binary
`Int` arithmetic (`Closing.Input.CalleeEntryReady.intArithCallRefines_linked`, and
`Closing.Input.CalleeEntryReady.intArithCallRefinesOver_linked` at the inline-closure header)
takes a body whose holes call these operations: `intArithNode?` finds the lowered function of an
operation (`IntArithClight.Operation`) with the proof of its slice (`IntArithRun.Slice.ofInput`),
`IntArithNode.targets` gives its call targets at every name whose C function is the operation's
(`intArithNames`), and `intArithSelection` gives the list of the selected operations with the
proof that each has its slice. `Int.neg` and the division and remainder operations have no node.
-/

namespace LeanCodegen.Tactic.Codegen.Calls

open Lean Meta
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Header

/-- The binary `Int` operations of the contract route: `Int.add`, `Int.sub` and `Int.mul`. -/
def intArithOperations : List IntArithClight.Operation := [.add, .sub, .mul]

/-- The names whose calls are calls of the C function of `operation`: the source name of its
extern (`Int.add`, `Int.sub`, `Int.mul`) and every other constant with its C function
(`Source.externNames` with that canonical name). -/
def intArithNames (operation : IntArithClight.Operation) : List Name :=
  Source.externNames.filter (Source.canonical · == (IntArithBig.contractOp operation).source)

/-- The operation and the callee of `hole` when `hole` is a `let` of a full application of a name
of `intArithNames operation`. -/
def intArithCall? : Code .impure → Option (IntArithClight.Operation × Name)
  | .let declaration _ => match declaration.value with
    | .fap name _ =>
        (intArithOperations.find? fun operation => (intArithNames operation).contains name).map
          (·, name)
    | _ => none
  | _ => none

/-- Whether `code` calls a name of `intArithNames operation` (`intArithCall?`) in a `let` of its
spine or of an arm of one of its `cases` blocks: the operations of the contract route at the
inline-closure header, whose search steps the projections before such a call. -/
partial def callsIntArith (operation : IntArithClight.Operation) : Code .impure → Bool
  | .let declaration next =>
      ((intArithCall? (.let declaration next)).any (·.1 == operation)) ||
        callsIntArith operation next
  | .cases cases => cases.alts.any fun alternative => callsIntArith operation alternative.getCode
  | _ => false

/-- The operation `operation` as an expression. -/
def quoteOperation : IntArithClight.Operation → Expr
  | .add => mkConst ``IntArithClight.Operation.add
  | .sub => mkConst ``IntArithClight.Operation.sub
  | .mul => mkConst ``IntArithClight.Operation.mul

/-- The function of an operation `operation` that the lowered file of an evaluation defines at the
LP64 identifier of its symbol, with the membership proof over a `Closing.Input` of the function
and the proof of `IntArithRun.Slice input.program operation` (`IntArithRun.Slice.ofInput`). -/
structure IntArithNode where
  operation : IntArithClight.Operation
  function : Clight.Function
  member : Expr
  slice : Expr

/-- The function of `operation` that the lowered file of `evaluation` defines, with the adapted
`lean_is_scalar`, `lean_scalar_to_int64` and `lean_int64_to_int` and the externals
`lean_big_int64_to_int` and of the slow path of `operation`, with the membership and slice proofs
over `input`, whose distinct definition names are `namesNodup`: the slice takes the functions
`lean_unbox` and `lean_box` of the header, the inline-closure header when `inline` and the LP64
header otherwise (`NatArithRun.sliceHeaderDefinitions`), so none is taken when the input is
`filtered` and the lowered file defines one of them (`NatArithRun.headerKept`). The kernel checks
the lookups of the slice by `Eq.refl`. -/
def intArithNode? (evaluation : Evaluation) (input namesNodup : Expr) (inline : Bool)
    (operation : IntArithClight.Operation) : MetaM (Option IntArithNode) := do
  let lowered := evaluation.lowered.definitions
  let source := LP64ClightContext.sourceIdentifier
  let symbol := source (IntArithClight.Kind.binary operation).symbol
  let some (.function (.internal function)) := lowered.lookup symbol | return none
  let some isScalar := lowered.lookup (source NatCompareClight.isScalarName) | return none
  let some scalarToInt64 := lowered.lookup (source NatCompareClight.scalarToInt64Name)
    | return none
  let some int64ToInt := lowered.lookup (source IntArithClight.int64ToIntName) | return none
  let some bigInt64ToInt := lowered.lookup (source IntArithClight.bigInt64ToIntName)
    | return none
  let some big := lowered.lookup (source (IntArithClight.Kind.binary operation).bigName)
    | return none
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
  let slice := mkAppN (mkConst ``IntArithRun.Slice.ofInput)
    #[input, quoteOperation operation, namesNodup, ← found isScalar, ← found scalarToInt64,
      ← found int64ToInt, ← found bigInt64ToInt, ← found big, keptE]
  return some { operation, function, slice
                member := ← loweredMember input symbol (.function (.internal function)) }

/-- The call targets of `node` at each name of `intArithNames node.operation` in a module over
`program` whose map `functions` maps the name to `node.function` (`CallTarget`; the kernel checks
the lookup), with the distinct definition names `namesNodup` of the program. -/
def IntArithNode.targets (node : IntArithNode) (program functions namesNodup : Expr) :
    List Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote node.function))
  (intArithNames node.operation).map fun name =>
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
      #[program, functions, toExpr name,
        quote (LP64ClightContext.sourceIdentifier
          (IntArithClight.Kind.binary node.operation).symbol), quote node.function,
        lookup, node.member, namesNodup]

/-- The selection of the operations of `nodes` with its slice proof over the input `input`, the
arguments `arithSelected` and `arithSliced` of
`Closing.Input.CalleeEntryReady.intArithCallRefines_linked`: the list of the operations and the
proof of `∀ operation ∈ arithSelected, IntArithRun.Slice input.program operation` from the slices
of the nodes (`List.forall_mem_cons`, `List.forall_mem_nil`). -/
def intArithSelection (input : Expr) (nodes : List IntArithNode) : MetaM (Expr × Expr) := do
  let operationType := mkConst ``IntArithClight.Operation
  let sliceOf ← withLocalDeclD `operation operationType fun operation =>
    mkLambdaFVars #[operation]
      (mkApp2 (mkConst ``IntArithRun.Slice) (mkApp (mkConst ``Closing.Input.program) input)
        operation)
  let rec proof : List IntArithNode → MetaM Expr
    | [] => mkAppOptM ``List.forall_mem_nil #[some operationType, some sliceOf]
    | node :: rest => do
      let restE ← mkListLit operationType (rest.map (quoteOperation ·.operation))
      let cons ← mkAppOptM ``List.forall_mem_cons
        #[some operationType, some sliceOf, some (quoteOperation node.operation), some restE]
      mkAppM ``Iff.mpr #[cons, ← mkAppM ``And.intro #[node.slice, ← proof rest]]
  return (← mkListLit operationType (nodes.map (quoteOperation ·.operation)), ← proof nodes)

end LeanCodegen.Tactic.Codegen.Calls
