/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.ClosedTerms
import CertiLean.Tactic.Certify.Route.World

/-!
# The closed terms of a certificate as the program computes them

The claim of a function over every closed world (`RouteEverywhere`) asks that its closed terms reach
only closures of certified functions. This module gives the generator what it needs to replace that
condition by the contents that the program gives the closed terms (`EndToEnd.ClosedTerms.Computed`):

* `originOf`: where the closed terms of a module come from, by the recording: the static objects of
  the C file (`StaticInitial.plan`), the initializers in the order of their reads
  (`CountedRoute.initializationOrder`), and the functions of the closures that these can make. An
  initializer that applies a closure is an error, for the source model of these runs has no
  application, so the premise would hold for no caller;
* `completed`: the functions that a module has to have beside `f` to certify the functions of all
  these closures, until no other one is found;
* `Origin.termsE`, `Origin.sourceE`: the data of the claim (`EndToEnd.ClosedTerms.ofTables`) and the
  proof that they are those of the C file (`EndToEnd.ClosedTerms.of_tables`), by checks that the
  kernel evaluates.

It computes data only and states no theorem.
-/

namespace CertiLean.Tactic.Certify.RouteClosedTerms

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318

/-- Where the closed terms of a module come from (`EndToEnd.ClosedTerms`). -/
structure Origin where
  /-- The static objects of the C file that they reach. -/
  tables : StaticInitial.Tables
  /-- The closed terms that are static objects, each with its C name. -/
  statics : Array (Name × String)
  /-- The modules of the initializers, each after those of the closed terms that it reads. -/
  cells : Array CountedRoute.CellModule
  /-- The functions of the closures that they can hold. -/
  held : List Name

/-- Whether the module reads no closed term. -/
def Origin.isEmpty (origin : Origin) : Bool := origin.statics.isEmpty && origin.cells.isEmpty

/-- Where the closed terms come from that the definitions `members` of `evaluation` read, or why the
claim with these closed terms cannot be stated: a static object that the C file does not lay out, an
initializer that the counted route does not take, or one that applies a closure. -/
def originOf (recording : Recording) (evaluation : Evaluation) (members : List Nat) :
    Except String Origin := do
  let reads := CountedRoute.readsOf recording evaluation members
  let cells ← CountedRoute.initializationOrder recording evaluation reads fun _ => 0
  let bodies (cell : CountedRoute.CellModule) :=
    bodiesOf (CountedRoute.declarationsOf evaluation cell.members)
  if let some cell := cells.find? fun cell => CountedRoute.closureUse (bodies cell) == .applies then
    throw s!"the initializer of {cell.read.name} applies a closure"
  let statics := CountedRoute.groundOf reads cells
  let tables ← StaticInitial.plan evaluation recording statics
  let built := cells.toList.flatMap fun cell => CountedRoute.partiallyApplied (bodies cell)
  return { tables, statics, cells, held := (tables.functions.map (·.2) ++ built).eraseDups }

/-- The functions `roots` with those that the module of the definition `f` of `evaluation` has to have
too, so that it has the function of every closure that its closed terms can hold (`Origin.held`): with
more functions the module reads more closed terms, so this goes on until there is no other one.
`outside` gives for a module with such functions those that it only partially applies and that the
counted route does not take (`CountedRoute.candidate`). An error, with the reason, when there is no
such module, or when it partially applies a function that it does not have, for then there is no claim
over every closed world. -/
def completed (f : Name) (recording : Recording) (evaluation : Evaluation) (roots : List Name)
    (outside : List Name → List Name) : Except String (List Name) := do
  let mut roots := roots
  for _ in [:evaluation.definitions.length + 1] do
    let members ← CountedRoute.candidate f recording evaluation roots (applies := true)
      (outside := outside roots)
    let declarations := CountedRoute.declarationsOf evaluation members
    let isMember (name : Name) := declarations.any (·.name == name)
    let missing := (← originOf recording evaluation members).held.filter (!isMember ·)
    if missing.isEmpty then
      if let some other := (CountedRoute.partiallyApplied (bodiesOf declarations)).find?
          (!isMember ·) then
        throw s!"the module partially applies {other}, which is not one of its functions"
      return roots
    roots := roots ++ missing
  throw "the functions of the closures in closed terms did not stabilize"

/-- The entry of the closed term `read` in a table of once cells. A constant that the initializer of
the module assigns has no cell, and its slot is there twice. -/
private def entryE (read : CountedRoute.InitializerRead) : MetaM Expr := do
  let slot := Once.identifierE read.cName
  let cell := if read.direct then slot else Once.identifierE (read.cName ++ "_once")
  let type := mkApp2 (mkConst ``Lean.Expr.const) (toExpr read.typeName)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Level))
  mkAppM ``Prod.mk
    #[toExpr read.name, ← mkAppM ``Prod.mk #[type, ← mkAppM ``Prod.mk #[slot, cell]]]

/-- The initializer with the module `cell`, by the positions of its declarations in the recording
(`EndToEnd.ClosedTerms.Initializer`). -/
private def initializerE (recording : Recording) (evaluation : Evaluation)
    (cell : CountedRoute.CellModule) : MetaM Expr := do
  let position (name : Name) : MetaM Nat := do
    let some position := recording.internalized.declarations.findIdx? (·.name == name)
      | throwError "the recording has no declaration {name}"
    return position
  let calls := (CountedRoute.declarationsOf evaluation cell.members).map (·.name)
  return mkAppN (mkConst ``ClosedTerms.Initializer.mk)
    #[← entryE cell.read, toExpr (← position cell.read.name), toExpr (← calls.mapM position),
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

/-- The proof that the data `termsE`, which unfold to those of `Origin.termsE`, are those of the C file
of `inputE` for the closed terms of the function `functionE` (`EndToEnd.ClosedTerms.Of`). -/
def Origin.sourceE (origin : Origin) (termsE functionE inputE : Expr) : MetaM Expr := do
  let some terms ← unfoldDefinition? termsE | throwError "no data of the closed terms"
  let rule := mkConst ``ClosedTerms.of_tables
  let statement ← inferType rule
  let #[_, positions, splits, functions, statics, initializers, held] := terms.getAppArgs
    | throwError "unexpected data of the closed terms{indentExpr terms}"
  let arguments := #[inputE, functionE, positions, splits, functions, statics, initializers, held,
    termsE, ← mkEqRefl termsE, RunCheck.trueRefl, RunCheck.trueRefl, RunCheck.trueRefl]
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
