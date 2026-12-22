/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.NatArithCalls
import CertiLean.Tactic.Certify.NatAbsCalls
import CertiLean.Tactic.Header.NatCallDropsModule

/-!
# The externals of the exported `Nat` runtime functions

The proof that a program declares the functions of the `Nat` table (`Source.Model.NatCallOp`) as the
contracts of the counted routes read them. It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open CertiLean.EndToEnd
open CertiLean.Tactic

/--
The proof of the statement `externals` (such as `NatExternal.Externals`) of the program
`programE` about every operation of the table of C functions. Prove one lookup for each
member of `all`, then apply `mem_all` to cover every operation, including constructors with
arguments. Each case uses `Or.inl` or `Or.inr` of `Eq.refl` after a supplied prediction or
kernel reduction at the C name of the operation. The kernel verifies
the entire function lookup when the theorem that uses it is added. A program that
defines an operation with another function fails that check.
-/
private def tableExternalsUsing (externals tableName : Name) (programE : Expr)
    (present : Name → Option Bool) : TermElabM Expr := do
  let opType := mkConst tableName
  let .forallE _ _ body _ ← unfoldDefinition (mkApp (mkConst externals) programE)
    | throwError "`{externals}` is no statement about every operation of the table"
  let case (op : Expr) : TermElabM Expr := do
    let statement := body.instantiate1 op
    let_expr Or isNone isSome := statement
      | throwError "the case of {op} is no disjunction{indentExpr statement}"
    let_expr Eq _ fundefE noneE := isNone
      | throwError "the case of {op} is no equation{indentExpr isNone}"
    let_expr Eq _ _ someE := isSome
      | throwError "the case of {op} is no equation{indentExpr isSome}"
    let absent ← match op.getAppFn.constName?.bind present with
      | some found => pure (!found)
      | none => pure ((← Body.kernelWhnf fundefE).isAppOf ``Option.none)
    if absent then
      return mkApp3 (mkConst ``Or.inl) isNone isSome
        (← mkExpectedTypeHint (← mkEqRefl noneE) isNone)
    return mkApp3 (mkConst ``Or.inr) isNone isSome
      (← mkExpectedTypeHint (← mkEqRefl someE) isSome)
  let motive := Expr.lam `op opType body .default
  let mut tail := mkApp (mkConst ``List.nil [0]) opType
  let mut proof := mkApp2 (mkConst ``Body.forall_mem_nil_of) opType motive
  for op in (← Body.listElements (mkConst (tableName ++ `all))).reverse do
    proof := mkAppN (mkConst ``Body.forall_mem_cons_of)
      #[opType, motive, op, tail, ← case op, proof]
    tail := mkApp3 (mkConst ``List.cons [0]) opType op tail
  let member := mkApp (mkConst (tableName ++ `mem_all)) (.bvar 0)
  return .lam `op opType (mkApp2 proof (.bvar 0) member) .default

/-- Build the proof directly from kernel reduction if no lowered unit is available. -/
def tableExternals (externals tableName : Name) (programE : Expr) : TermElabM Expr :=
  tableExternalsUsing externals tableName programE (fun _ => none)

/-- Use the evaluated translation unit to predict which disjunct to prove.
Every result is still checked definitionally against the actual program. -/
def natExternalsAt (programE : Expr) (evaluation : Evaluation) : TermElabM Expr := do
  let tableName := ``Source.Model.NatCallOp
  let some (.inductInfo table) := (← getEnv).find? tableName
    | throwError "no table {tableName}"
  let ops := table.ctors.zip Source.Model.NatCallOp.all
  tableExternalsUsing ``Tactic.Header.NatExternal.Externals tableName programE fun name =>
    (ops.lookup name).map fun op =>
      evaluation.lowered.definitions.any fun definition =>
        definition.1 == CertiLean.EmitC.LP64ClightContext.sourceIdentifier op.symbol

/-- The proof of `NatExternal.Externals` of the program `programE`, at the table of the exported
`Nat` runtime functions (`tableExternals`). -/
def natExternals (programE : Expr) : TermElabM Expr :=
  tableExternals ``Tactic.Header.NatExternal.Externals ``Source.Model.NatCallOp programE

end CertiLean.Tactic.Certify.Verdict
