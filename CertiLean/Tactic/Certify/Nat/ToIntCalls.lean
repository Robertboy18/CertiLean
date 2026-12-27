/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Calls

/-!
# The `Int.ofNat` calls of the tied contract route

A lowered unit that declares `lean_nat_to_int`, the C function of `Int.ofNat`, defines it by its
Clight1 body and declares the external `lean_big_size_t_to_int` that its big branch calls
(`ToClight.natToIntDefinitions`), at the identifiers `Contract.IntOfNat.lp64Identifiers` under the
LP64 header (`Contract.IntOfNat.natToIntDefinitions_lp64`). The contract route of certify
(`Closing.Input.CalleeEntryReady.contractCallRefines_linked`) takes a body whose holes call
`Int.ofNat`: `natToIntNode?` finds the lowered `lean_nat_to_int` with the membership proofs of
`Contract.IntOfNat.Slice` (`Contract.IntOfNat.Slice.lp64`), `NatToIntNode.targets` gives its call
targets at every name whose C function is `lean_nat_to_int` (`natToIntNames`), and
`natToIntSelection` gives the selection of `lean_nat_to_int` with its slice proof.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The names whose calls are calls of `lean_nat_to_int`: `Int.ofNat` and every other constant
with its C function (`Source.externNames` with the canonical name `Int.ofNat`). -/
def natToIntNames : List Name :=
  Source.externNames.filter (Source.canonical · == ``Int.ofNat)

/-- The callee of `hole` when `hole` is a `let` of a full application of a name of
`natToIntNames`. -/
def natToIntCallee? : Code .impure → Option Name
  | .let declaration _ => match declaration.value with
    | .fap name _ => if natToIntNames.contains name then some name else none
    | _ => none
  | _ => none

/-- The function `lean_nat_to_int` that the lowered file of an evaluation defines at the LP64
identifier of `NatToIntClight.symbol`, with the membership proof over a `Closing.Input` of the
function and the proof of `true = true → Contract.IntOfNat.Slice input.program lp64Identifiers`
(`Contract.IntOfNat.Slice.lp64`). -/
structure NatToIntNode where
  function : Clight.Function
  member : Expr
  sliced : Expr

/-- The `lean_nat_to_int` that the lowered file of `evaluation` defines, with the adapted
`lean_is_scalar` and the external `lean_big_size_t_to_int` at `Contract.IntOfNat.lp64Identifiers`,
with the membership proofs over `input`, whose program is `program` with the distinct definition
names `namesNodup`, and the `lean_unbox` of the header (`unboxMember?`: the external of the LP64
header, or the function that the inline-closure header defines when `inline`). -/
def natToIntNode? (evaluation : Evaluation) (input program namesNodup : Expr) (inline : Bool) :
    MetaM (Option NatToIntNode) := do
  let ids := CompCert.V318.Concrete.Runtime.Contract.IntOfNat.lp64Identifiers
  let symbol := LP64ClightContext.sourceIdentifier NatToIntClight.symbol
  let some (.function (.internal function)) := evaluation.lowered.definitions.lookup symbol
    | return none
  let some isScalar := evaluation.lowered.definitions.lookup ids.isScalar | return none
  let some big := evaluation.lowered.definitions.lookup ids.big | return none
  let some unbox ← unboxMember? input ids.unbox inline | return none
  let slice := mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.Contract.IntOfNat.Slice.lp64)
    #[program, namesNodup, ← loweredMember input ids.isScalar isScalar, unbox,
      ← loweredMember input ids.big big]
  let sliced ← withLocalDeclD `chosen (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true))
    fun chosen => mkLambdaFVars #[chosen] slice
  return some { function, sliced
                member := ← loweredMember input symbol (.function (.internal function)) }

/-- The call targets of `node` at each name of `natToIntNames` in a module over `program` whose
map `functions` maps the name to `node.function` (`CallTarget`; the kernel checks the lookup), with
the distinct definition names `namesNodup` of the program. -/
def NatToIntNode.targets (node : NatToIntNode) (program functions namesNodup : Expr) :
    List Expr :=
  let functionType := mkConst ``Clight.Function
  let lookup := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) functionType)
    (mkApp2 (mkConst ``Option.some [0]) functionType (quote node.function))
  natToIntNames.map fun name =>
    mkAppN (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget.mk)
      #[program, functions, toExpr name,
        quote (LP64ClightContext.sourceIdentifier NatToIntClight.symbol), quote node.function,
        lookup, node.member, namesNodup]

/-- The identifiers of the slice of `lean_nat_to_int`, `Contract.IntOfNat.lp64Identifiers`. -/
def natToIntIdsE : Expr :=
  mkConst ``CompCert.V318.Concrete.Runtime.Contract.IntOfNat.lp64Identifiers

/-- The selection of `lean_nat_to_int` on the contract route with its slice proof, the
arguments `intSelected` and `intSliced` of
`Closing.Input.CalleeEntryReady.contractCallRefines_linked` over the program `program`: at a node
(`natToIntNode?`), `true` with `NatToIntNode.sliced`; otherwise `false` with the proof of
`false = true → Contract.IntOfNat.Slice program lp64Identifiers` by `absurd`. -/
def natToIntSelection (program : Expr) : Option NatToIntNode → MetaM (Expr × Expr)
  | some node => return (mkConst ``Bool.true, node.sliced)
  | none => do
    let sliceType := mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.Contract.IntOfNat.Slice)
      program natToIntIdsE
    let sliced ← withLocalDeclD `chosen (← mkEq (mkConst ``Bool.false) (mkConst ``Bool.true))
      fun chosen => do
        mkLambdaFVars #[chosen] (← mkAppOptM ``absurd
          #[none, sliceType, chosen, mkConst ``Bool.false_ne_true])
    return (mkConst ``Bool.false, sliced)

end CertiLean.Tactic.Certify.Calls
