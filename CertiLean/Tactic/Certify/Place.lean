/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Search
public import CertiLean.EndToEnd.Closing.Once.Place

/-!
# Proofs of lookups in the lowered file

The premises of the routes that ask what `List.lookup` finds in the definitions of the lowered file
of an input, proved from the places of the definitions (`placesOf`): the kernel compares the pair at
a place with the pair of the premise, and does not compute the numbers of the names before it.
`lookupE` proves that the file defines a C name as a definition, `definedE` that it defines the
name, and `reducedPremise` leaves of a lookup, and of the check of a table of once cells
(`OnceStatics.cellsDefinedCheck`), what is said about the definitions at the places. A name that the
file does not state as `LP64ClightContext.sourceIdentifier` of a literal has no place here; its lookup is
then left to the evaluation of the kernel.
-/

public meta section

namespace CertiLean.Tactic.Certify.Place

open Lean Meta
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The C name of the identifier `e`, when `e` is `LP64ClightContext.sourceIdentifier` of a
literal. -/
private def sourceName? (e : Expr) : Option String :=
  match e.getAppFnArgs with
  | (``LP64ClightContext.sourceIdentifier, #[.lit (.strVal name)]) => some name
  | _ => none

/-- The C names among `names` that the lowered file of the input `inputE` defines, each with the
place of its definition, in the order of the file. -/
def placesOf (inputE : Expr) (names : List String) : MetaM (List (String × Nat)) := do
  let mut rest := mkApp (mkConst ``ToClight.LoweredTranslationUnit.definitions)
    (mkApp (mkConst ``Evaluation.lowered) (mkApp (mkConst ``Closing.Input.evaluation) inputE))
  let mut missing := names.eraseDups
  let mut found := []
  let mut place := 0
  while !missing.isEmpty do
    let (``List.cons, #[_, entry, next]) := (← Body.kernelWhnf rest).getAppFnArgs | break
    if let (``Prod.mk, #[_, _, identifier, _]) := (← Body.kernelWhnf entry).getAppFnArgs then
      if let some name := sourceName? identifier then
        if missing.contains name then
          missing := missing.erase name
          found := (name, place) :: found
    rest := next
    place := place + 1
  return found.reverse

/-- `Eq.refl value` at the type `type` in `Type`. -/
private def refl (type value : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) type value

/-- The proof that `List.lookup` finds the definition `definitionE` at the identifier `identifierE`
of the C name `name` in the lowered file of the input `inputE`. -/
def lookupE (inputE : Expr) (name : String) (identifierE definitionE : Expr) : MetaM Expr := do
  let identifierType := mkConst ``Clight.Ident
  let definitionType := mkConst ``Clight.GlobDef
  let some (_, place) := (← placesOf inputE [name]).head?
    | return refl (mkApp (mkConst ``Option [.zero]) definitionType)
        (mkApp2 (mkConst ``Option.some [.zero]) definitionType definitionE)
  let pairType := mkApp2 (mkConst ``Prod [.zero, .zero]) identifierType definitionType
  let pair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) identifierType definitionType identifierE
    definitionE
  return mkApp5 (mkConst ``Closing.Input.lookup_of_getElem?) inputE (toExpr place) identifierE
    definitionE (refl (mkApp (mkConst ``Option [.zero]) pairType)
      (mkApp2 (mkConst ``Option.some [.zero]) pairType pair))

/-- The place of the C name `name` with the identifier `identifierE` in the lowered file of the
input `inputE`, with the proof that the definition there has this identifier. -/
def placeE? (inputE : Expr) (name : String) (identifierE : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some (_, place) := (← placesOf inputE [name]).head? | return none
  let identifierType := mkConst ``Clight.Ident
  return some (toExpr place, refl (mkApp (mkConst ``Option [.zero]) identifierType)
    (mkApp2 (mkConst ``Option.some [.zero]) identifierType identifierE))

/-- The proof that the lowered file of the input `inputE` defines the C name `name`, whose
identifier is `identifierE`. -/
def definedE (inputE : Expr) (name : String) (identifierE : Expr) : MetaM Expr := do
  let some (placeE, found) ← placeE? inputE name identifierE
    | return refl (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp4 (mkConst ``Closing.Input.isSome_lookup_of_getElem?) inputE placeE identifierE found

/-- The input whose lowered file has the definitions `definitionsE`. -/
private def inputOf? (definitionsE : Expr) : Option Expr := do
  let_expr ToClight.LoweredTranslationUnit.definitions lowered := definitionsE | none
  let_expr Evaluation.lowered evaluation := lowered | none
  let_expr Closing.Input.evaluation input := evaluation | none
  return input

/-- A premise that the kernel checks by evaluation, and the proof of `premise` from a proof of it.
For the lookup of a C name in the lowered file of an input it is the pair at the place of the name
(`Closing.Input.lookup_of_getElem?`), for the check of a table of once cells of such a file the same
check on the definitions of the names in the table (`OnceStatics.cellsDefinedCheck_of_places`), and
for any other premise `premise` itself. -/
def reducedPremise (premise : Expr) : MetaM (Expr × (Expr → Expr)) := do
  let some (_, value, expected) := premise.eq? | return (premise, id)
  let premiseOf (rule : Expr) : MetaM (Expr × (Expr → Expr)) := do
    let .forallE _ needed _ _ ← inferType rule | return (premise, id)
    return (needed, mkApp rule)
  match_expr value with
  | List.lookup _ _ _ identifier definitions =>
    let some input := inputOf? definitions | return (premise, id)
    let_expr Option.some _ definition := expected | return (premise, id)
    let some name := sourceName? (← whnfR identifier) | return (premise, id)
    let some (_, place) := (← placesOf input [name]).head? | return (premise, id)
    premiseOf (mkApp4 (mkConst ``Closing.Input.lookup_of_getElem?) input (toExpr place) identifier
      definition)
  | OnceStatics.cellsDefinedCheck definitions cells chunk =>
    let some input := inputOf? definitions | return (premise, id)
    let names ← IO.mkRef []
    cells.forEach fun e => (sourceName? e).forM fun name => names.modify (name :: ·)
    let places ← placesOf input (← names.get)
    if places.isEmpty then return (premise, id)
    premiseOf (mkApp5 (mkConst ``OnceStatics.cellsDefinedCheck_of_places) definitions cells chunk
      (mkApp (mkConst ``Closing.Input.definitions_distinct) input) (toExpr (places.map (·.2))))
  | _ => return (premise, id)

/-- The proof of `premise` by evaluation in the kernel (`Eq.refl`), after `reducedPremise`. -/
def evaluatedE (premise : Expr) : MetaM Expr := do
  let (needed, proof) ← reducedPremise premise
  let some (_, _, value) := needed.eq? | throwError "expected an equation{indentExpr needed}"
  return proof (← mkEqRefl value)

end CertiLean.Tactic.Certify.Place
