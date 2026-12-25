/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.ContractModule.Profile
import CertiLean.Tactic.Certify.Counted.Index
import CertiLean.Tactic.Certify.Route.Claim
import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The calls of the tables of standard externs, for the driver of the counted route

A module on the counted route may call the operations of the tables of standard externs
(`Primitives.withTables`). The driver asks here:

* `isTableCall`: whether a node of a body is such a call;
* `undefinedReason?`: whether the program defines an operation that the route has no refinement for
  (`RouteNeeds.missing`), which is the reason of a rejection;
* `tablesDefined`: the proof of `TablesDefined` for the premise `ExternsReady` of the claims, from
  evaluations of the kernel: a table that the program does not define at all takes one, the others
  their own checks of the definitions.

`TablesDefined.restrict` reuses the checked definitions when two callers need
different sets of operations from the same program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- The definitions in a program are independent of the caller's memory
requirements. When the enabled operations change, check just the new list
of operations that must be absent. -/
theorem TablesDefined.restrict {need : RouteConfig} {program : CheckedProgram}
    {excluded : List Lean.Name} (checked : TablesDefined need program excluded)
    (next : RouteConfig) (omitNames : List Lean.Name)
    (missing : definesAny (next.missing omitNames) program = false) :
    TablesDefined next program omitNames :=
  ⟨checked.nodup, checked.arrays, checked.nats, checked.exacts, checked.runtimeCalls, missing⟩

/-- A changed set of enabled operations may require a different absence
check. The program has already passed it for all previously missing names.
Check the function index only for symbols outside that list. -/
theorem TablesDefined.recheck {need : RouteConfig} {program : CheckedProgram}
    {excluded : List Lean.Name} (checked : TablesDefined need program excluded)
    (next : RouteConfig) (omitNames : List Lean.Name)
    (fresh : indexedAny ((next.missing omitNames).filter fun symbol =>
      !(need.missing excluded).contains symbol) program = false) :
    TablesDefined next program omitNames := by
  apply checked.restrict next omitNames
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨entry, defined, matched⟩ := List.any_eq_true.mp hit
  obtain ⟨kind, found⟩ := Bool.and_eq_true_iff.mp matched
  obtain ⟨symbol, listed, same⟩ := List.any_eq_true.mp found
  by_cases old : symbol ∈ need.missing excluded
  · exact Bool.false_ne_true (checked.missing.symm.trans (List.any_eq_true.mpr
      ⟨entry, defined, Bool.and_eq_true_iff.mpr
        ⟨kind, List.any_eq_true.mpr ⟨symbol, old, same⟩⟩⟩))
  · exact Bool.false_ne_true ((definesAny_of_indexed fresh).symm.trans (List.any_eq_true.mpr
      ⟨entry, defined, Bool.and_eq_true_iff.mpr
        ⟨kind, List.any_eq_true.mpr ⟨symbol, List.mem_filter.mpr
          ⟨listed, by simp [old]⟩, same⟩⟩⟩))

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp RuntimeTable CallFamily AnswerOp)

/-- Whether `code` starts with the call of a name of `names`. -/
def callsName (names : List Name) : Code .impure → Bool
  | .let declaration _ => match declaration.value with
      | .fap name _ => names.contains name
      | _ => false
  | _ => false

/-- Whether `code` starts with the call of an operation of a table of standard externs. -/
def isTableCall : Code .impure → Bool := callsName CertiLean.Runtime.Primitives.tableNames

/-- Whether the translation unit of `evaluation` defines a C function of a name of `symbols`. -/
def definesSymbol (evaluation : Evaluation) (symbols : List String) : Bool :=
  let identifiers := symbols.map EmitC.LP64ClightContext.sourceIdentifier
  evaluation.lowered.definitions.any fun definition => identifiers.contains definition.1

/-- Why the route does not take a module with calls of the tables at the switches `need`: the
translation unit of `evaluation` defines an operation that has no refinement on the route. -/
def undefinedReason? (evaluation : Evaluation) (need : RouteConfig)
    (excluded : List Name := []) : Option String :=
  ((need.missing excluded).find? fun symbol => definesSymbol evaluation [symbol]).map fun symbol =>
    s!"the counted route has no refinement for the calls of {symbol} beside calls of the tables of \
      standard externs"

/-- The proof of `TablesDefined need program` for the program `program` of `input`, whose definition
names are distinct by `nodup`, by `TablesDefined.of_checks`: the translation unit of `evaluation` tells
which tables the program defines, and the kernel checks the proof against the program. The proof for a
runtime table that it defines is `Verdict.definitionChecks`, whose statement is
`(routeTable kind).Defined program`. -/
def tablesDefined (evaluation : Evaluation) (needE input program nodup excluded : Expr) :
    TermElabM Expr := do
  let falseE := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
  let statement ← inferType (mkConst ``TablesDefined.of_checks)
  -- Use the same index for the missing operations and every absent table.
  let absentProof (type : Expr) : TermElabM Expr := do
    let_expr Eq _ lhs _ := type | throwError "unexpected absence check{indentExpr type}"
    let_expr definesAny symbols p := lhs | throwError "unexpected table test{indentExpr lhs}"
    return mkApp3 (mkConst ``definesAny_of_indexed) symbols p falseE
  let either (symbols : List String) (type : Expr) (check : TermElabM Expr) : TermElabM Expr := do
    let_expr Or absent present := type | throwError "unexpected premise{indentExpr type}"
    if definesSymbol evaluation symbols then
      return mkApp3 (mkConst ``Or.inr) absent present (← check)
    return mkApp3 (mkConst ``Or.inl) absent present (← absentProof absent)
  let checks (table : Body.ExternTable) : TermElabM Expr :=
    Verdict.definitionChecks table evaluation input program nodup
  let mut arguments := #[needE, program, excluded, nodup]
  for (symbols, check) in ([
      (ArrayOp.all.map ArrayOp.symbol, Verdict.arrayExternals evaluation program nodup),
      (NatCallOp.all.map NatCallOp.symbol, checks .nat),
      (ExactOp.all.map ExactOp.symbol, checks .exacts)] : List (List String × TermElabM Expr)) do
    arguments := arguments.push
      (← either symbols (← ContractModule.binderAt statement arguments) check)
  let .forallE name domain body info ← ContractModule.binderAt statement arguments
    | throwError "`TablesDefined.of_checks` has no premise about every runtime table"
  let fixedBody := body.instantiate1 (mkApp (mkConst ``CallFamily.fixed) (.bvar 0))
  let cases ← RuntimeTable.kinds.toArray.mapM fun kind =>
    either (kind.all.map kind.table.symbol) (fixedBody.instantiate1 (toExpr kind)) (checks (.runtime kind))
  let fixed := mkAppN (mkConst ``RuntimeTable.rec [0])
    (#[.lam name (mkConst ``RuntimeTable) fixedBody info] ++ cases)
  let answers ← either (AnswerOp.all.map AnswerOp.symbol) (body.instantiate1 (mkConst ``CallFamily.answers))
    (Verdict.tableExternals ``FreshAnswers.Externals ``AnswerOp program evaluation
      (AnswerOp.all.map AnswerOp.symbol))
  arguments := arguments.push (mkApp3 (mkConst ``CallFamily.rec [0]) (.lam name domain body info) fixed answers)
  let missing ← absentProof (← ContractModule.binderAt statement arguments)
  return mkAppN (mkConst ``TablesDefined.of_checks) (arguments.push missing)

end CertiLean.Tactic.Certify.CountedRoute
