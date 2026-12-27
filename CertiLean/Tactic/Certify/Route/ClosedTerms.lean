/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ProgramStates
public import CertiLean.Tactic.Certify.Counted.ClosedTerms
public import CertiLean.Tactic.Certify.Route.World

/-!
# The closed terms of a certificate as the program computes them

The claim of a function over every closed world (`RouteEverywhere`) asks that its closed terms reach
only closures of certified functions. This module gives the generator what it needs to replace that
condition by the states that the program reaches (`EndToEnd.ClosedTerms.Reached`), where the closed
terms have the contents that the program computes (`EndToEnd.ClosedTerms.Computed`), from where the
closed terms of the module come (`originOf`):

* `Origin.termsE`, `Origin.sourceE`: the data of the claim (`EndToEnd.ClosedTerms.ofTables`) and the
  proof that they are those of the C file (`EndToEnd.ClosedTerms.of_tables`), by checks that the
  kernel evaluates;
* `Origin.inPlaceE`: the proof that the setters and the deletions of the initializers act on counted
  objects (`EndToEnd.ClosedTerms.inPlace_ofTables`), by one more such check. So every call of a
  certified function leads from a state of the program to another one
  (`EndToEnd.ClosedTerms.Reached.call`).

It computes data only and states no theorem.
-/

public meta section

namespace CertiLean.Tactic.Certify.RouteClosedTerms

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318

/-- The entry of the closed term `read` in a table of once cells. A constant that the initializer of
the module assigns has no cell, and its slot is there twice. -/
private def entryE (read : CountedRoute.InitializerRead) : MetaM Expr := do
  let slot := Once.identifierE read.cName
  let cell := if read.direct then slot else Once.identifierE (read.cName ++ "_once")
  let type := mkApp2 (mkConst ``Lean.Expr.const) (toExpr read.typeName)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Level))
  mkAppM ``Prod.mk
    #[toExpr read.name, ← mkAppM ``Prod.mk #[type, ← mkAppM ``Prod.mk #[slot, cell]]]

/-- The position of the declaration `name` in the recording. -/
private def position (recording : Recording) (name : Name) : MetaM Nat := do
  let some position := recording.internalized.declarations.findIdx? (·.name == name)
    | throwError "the recording has no declaration {name}"
  return position

/-- The initializer with the module `cell`, by the positions of its declarations in the recording
(`EndToEnd.ClosedTerms.Initializer`). -/
private def initializerE (recording : Recording) (evaluation : Evaluation)
    (cell : CountedRoute.CellModule) : MetaM Expr := do
  let calls := CountedRoute.declarationsOf evaluation cell.members
  return mkAppN (mkConst ``ClosedTerms.Initializer.mk)
    #[← entryE cell.read, toExpr (← position recording cell.read.name),
      toExpr (← calls.mapM (position recording ·.name)),
      ← Statics.staticsExpr cell.reads.statics, ← Once.cellsE cell.reads.cells]

/-- The tables of `EndToEnd.ClosedTerms.ofTables` for the C file of `inputE`. -/
private def Origin.tablesE (origin : Origin) (recording : Recording) (evaluation : Evaluation)
    (inputE : Expr) : MetaM (Array Expr) := do
  let initializers ← mkListLit (mkConst ``ClosedTerms.Initializer)
    (← origin.cells.toList.mapM (initializerE recording evaluation))
  return #[inputE, toExpr origin.tables.positions, toExpr origin.tables.splits,
    toExpr origin.tables.functions, toExpr origin.statics.toList, initializers, toExpr origin.held]

/-- The data `ClosedTerms` of the closed terms, in the C file of `inputE`. -/
def Origin.termsE (origin : Origin) (recording : Recording) (evaluation : Evaluation)
    (inputE : Expr) : MetaM Expr :=
  return mkAppN (mkConst ``ClosedTerms.ofTables) (← origin.tablesE recording evaluation inputE)

/-- The tables of the data `termsE`, which unfold to those of `Origin.termsE`: the arguments of
`EndToEnd.ClosedTerms.ofTables`. -/
private def tablesOf (termsE : Expr) : MetaM (Array Expr) := do
  let some terms ← unfoldDefinition? termsE | throwError "no data of the closed terms"
  unless terms.isAppOfArity ``ClosedTerms.ofTables 7 do
    throwError "unexpected data of the closed terms{indentExpr terms}"
  return terms.getAppArgs

/-- The proof that the setters and the deletions of the initializers of the data `termsE` act on counted
objects (`EndToEnd.ClosedTerms.inPlace_ofTables`). The data unfold to those of `Origin.termsE`. -/
def Origin.inPlaceE (origin : Origin) (recording : Recording) (evaluation : Evaluation)
    (termsE : Expr) : MetaM Expr := do
  let places ← (initializersOf evaluation origin.cells).mapM (position recording ·.name)
  return mkAppN (mkConst ``ClosedTerms.inPlace_ofTables) <| (← tablesOf termsE) ++
    #[termsE, ← mkEqRefl termsE, toExpr origin.fieldReads, toExpr places, RunCheck.trueRefl]

/-- The proof that the data `termsE`, which unfold to those of `Origin.termsE`, are those of the C file
of `inputE` for the closed terms of the function `functionE` (`EndToEnd.ClosedTerms.Of`). It takes the
checks of the static objects from the certificate under `ns` when this has them for the same objects
(`StaticInitial.checks?`), and else the kernel evaluates them here. -/
def Origin.sourceE (origin : Origin) (ns : Name) (termsE functionE inputE : Expr) : MetaM Expr := do
  let rule := mkConst ``ClosedTerms.of_tables
  let statement ← inferType rule
  let #[_, positions, splits, functions, statics, initializers, held] ← tablesOf termsE
    | throwError "unexpected data of the closed terms{indentExpr termsE}"
  let checks := (← StaticInitial.checks? ns origin.tables origin.statics).getD
    (.replicate 3 RunCheck.trueRefl)
  let arguments := #[inputE, functionE, positions, splits, functions, statics, initializers, held,
    termsE, ← mkEqRefl termsE] ++ checks
  -- The table `field` of the function is a part of the table in the next premise.
  let part (arguments : Array Expr) (field : Name) (names : List Name) : MetaM (Array Expr) := do
    let_expr HasSubset.Subset listType _ _ all := ← ContractModule.binderAt statement arguments
      | throwError "expected a premise on the closed terms"
    let positions ← (← Body.listElements (← mkProjection functionE field)).toList.mapM fun entry => do
      let some name ← Body.decodeName (← mkProjection entry `fst)
        | throwError "no name of a closed term{indentExpr entry}"
      let some position := names.idxOf? name | throwError "no source of the closed term {name}"
      return position
    return arguments.push (CountedRoute.subsetE listType.appArg! all positions)
  let cells := origin.cells.toList.map (·.read.name)
  let arguments ← part arguments `pointers (origin.statics.toList.map (·.1) ++ cells)
  let arguments ← part arguments `cells cells
  return mkAppN rule (arguments.push RunCheck.trueRefl)

end CertiLean.Tactic.Certify.RouteClosedTerms
