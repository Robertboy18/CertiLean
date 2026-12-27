/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.CallDropsModule
public import CertiLean.Tactic.Certify.Nat.AbsCalls
public import CertiLean.Tactic.Certify.Nat.ArithCalls

/-!
# The externals of the runtime tables

The proof that a program declares the functions of a table of runtime operations as the
contracts of the counted routes read them. It is meta code and states no theorem itself.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd
open CertiLean.Tactic

/-- Predict a function lookup from the lowered unit. The tables use no symbol
of the LP64 helpers or headers. The prediction only chooses the branch to prove:
the kernel must check the actual lookup, including the full function if present. -/
def hasExtern (evaluation : Evaluation) (symbol : String) : Bool :=
  let id := EmitC.LP64ClightContext.sourceIdentifier symbol
  evaluation.lowered.definitions.any fun entry =>
    entry.1 == id && match entry.2 with | .function _ => true | _ => false

/-- The proof of `∀ x ∈ elements, motive x` from the proof of each element, of the type `type`. -/
def forallMem (type motive : Expr) (elements proofs : Array Expr) : Expr :=
  (elements.zip proofs).foldr (init := (mkApp (mkConst ``List.nil [0]) type,
      mkApp2 (mkConst ``Body.forall_mem_nil_of) type motive)) (fun (element, head) (tail, proof) =>
    (mkApp3 (mkConst ``List.cons [0]) type element tail,
      mkAppN (mkConst ``Body.forall_mem_cons_of) #[type, motive, element, tail, head, proof])) |>.2

/-- Check every operation of a runtime table. The C names in `symbols` are in
`all` order, including for operations with arguments. After choosing a disjunct
using the evaluated unit, prove its equation by reflexivity and use `mem_all`
to cover the table. No second kernel evaluation is needed for branch selection. -/
def tableExternals (externals tableName : Name) (programE : Expr) (evaluation : Evaluation)
    (symbols : List String) : TermElabM Expr := do
  let opType := mkConst tableName
  let .forallE _ _ body _ ← unfoldDefinition (mkApp (mkConst externals) programE)
    | throwError "`{externals}` is no statement about every operation of the table"
  let ops ← Body.listElements (mkConst (tableName ++ `all))
  unless ops.size == symbols.length do
    throwError "unexpected number of operations of {tableName}"
  let motive := Expr.lam `op opType body .default
  let proofs ← (ops.zip symbols.toArray).mapM fun (op, symbol) => do
    let statement := body.instantiate1 op
    let_expr Or isNone isSome := statement
      | throwError "the case of {op} is no disjunction{indentExpr statement}"
    let_expr Eq _ _ noneE := isNone
      | throwError "the case of {op} is no equation{indentExpr isNone}"
    let_expr Eq _ _ someE := isSome
      | throwError "the case of {op} is no equation{indentExpr isSome}"
    if hasExtern evaluation symbol then
      return mkApp3 (mkConst ``Or.inr) isNone isSome
        (← mkExpectedTypeHint (← mkEqRefl someE) isSome)
    return mkApp3 (mkConst ``Or.inl) isNone isSome (← mkExpectedTypeHint (← mkEqRefl noneE) isNone)
  let proof := forallMem opType motive ops proofs
  let member := mkApp (mkConst (tableName ++ `mem_all)) (.bvar 0)
  return .lam `op opType (mkApp2 proof (.bvar 0) member) .default

/-- Check the exported natural-number functions in table order. -/
def natExternalsAt (programE : Expr) (evaluation : Evaluation) : TermElabM Expr :=
  tableExternals ``Tactic.Header.NatExternal.Externals ``Source.Model.NatCallOp programE
    evaluation (Source.Model.NatCallOp.all.map Source.Model.NatCallOp.symbol)

end CertiLean.Tactic.Certify.Verdict
