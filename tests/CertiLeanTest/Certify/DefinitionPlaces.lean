/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Place
import CertiLeanTest.Certify.OnceRead

/-!
# Tests for the lookups in the lowered file by the places of its definitions

The premises of the once route state what `List.lookup` finds in the lowered file, and `Tactic.Certify.Place` proves
them from the places of the definitions. The tests ask the kernel about the file of `OnceRead.onceBinder`, which reads a
closed term through its cell.

* `placesOf` finds every name of the file at its own place, each once and in the order of the file, and no other name.
* The kernel accepts the proof of every lookup, and of the check of the cell, from the places. It refuses the definition
  of another name, and the slot in the place of the cell.
* A premise about a name that the file does not define stays as it is, and the kernel refuses its evaluation.
-/

namespace CertiLeanTest.Certify.DefinitionPlaces

open Lean Meta
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Tactic CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete.Runtime

/-- The input of the certificate. -/
def input : Expr := mkConst ``OnceRead.onceBinder.certified.input

/-- The definitions of its lowered file. -/
def definitions : Expr :=
  mkApp (mkConst ``ToClight.LoweredTranslationUnit.definitions)
    (mkApp (mkConst ``Evaluation.lowered) (mkApp (mkConst ``Closing.Input.evaluation) input))

/-- The identifier of the C name `name` as the file states it. -/
def identifier (name : String) : Expr := mkApp (mkConst ``LP64ClightContext.sourceIdentifier) (mkStrLit name)

/-- The C name and the definition at each place of the file. -/
def entries : MetaM (Array (String × Expr)) := do
  (← Body.listElements definitions).mapM fun entry => do
    let (``Prod.mk, #[_, _, key, definition]) := (← Body.kernelWhnf entry).getAppFnArgs
      | throwError "not a pair{indentExpr entry}"
    let (``LP64ClightContext.sourceIdentifier, #[.lit (.strVal name)]) := key.getAppFnArgs
      | throwError "not a C name{indentExpr key}"
    return (name, definition)

/-- The premise that the lookup of `name` finds `definition`. -/
def lookupPremise (name : String) (definition : Expr) : MetaM Expr := do
  mkEq (← mkAppM ``List.lookup #[identifier name, definitions]) (← mkSome (mkConst ``Clight.GlobDef) definition)

/-- The premise that the file defines the slot `slot` and the cell `cell` of a closed term, for a slot of 64 bits. -/
def cellsPremise (slot cell : String) : MetaM Expr := do
  let entry ← mkAppM ``Prod.mk #[toExpr `closed, ← mkAppM ``Prod.mk #[identifier slot, identifier cell]]
  let chunk := .lam `name (mkConst ``Name) (mkConst ``Clight.MemoryChunk.int64) .default
  mkEq (mkApp3 (mkConst ``OnceStatics.cellsDefinedCheck) definitions (← mkListLit (← inferType entry) [entry]) chunk)
    (mkConst ``Bool.true)

/-- Whether the kernel accepts `proof` as a proof of `statement`. -/
def accepts (statement proof : Expr) : MetaM Bool :=
  return (← getEnv).addDeclCore 0 1000000
    (.thmDecl { name := `checked, levelParams := [], type := statement, value := proof }) none matches .ok _

/-- Whether the kernel accepts the proof of `premise` by `Place.evaluatedE`, and whether it evaluates another premise,
on the definitions at some places. -/
def evaluated (premise : Expr) : MetaM (Bool × Bool) :=
  return (← accepts premise (← Place.evaluatedE premise), (← Place.reducedPremise premise).1 != premise)

run_meta
  let entries ← entries
  let names := entries.toList.map (·.1)
  let some (_, first) := entries[0]? | throwError "the file is empty"
  unless (← evaluated (← lookupPremise "no_such_name" first)) == (false, false) do
    throwError "a name that the file does not define has a definition"
  unless (← Place.placesOf input (names.reverse ++ "no_such_name" :: names)) == names.zipIdx do
    throwError "the places of the names are {← Place.placesOf input names}"
  for (name, definition) in entries, i in [0:entries.size] do
    let premise ← lookupPremise name definition
    unless (← evaluated premise) == (true, true) do throwError "{name}: the definition is not found at its place"
    unless ← accepts premise (← Place.lookupE input name (identifier name) definition) do
      throwError "{name}: the proof of the lookup is refused"
    let defined ← mkEq (← mkAppM ``Option.isSome #[premise.appFn!.appArg!]) (mkConst ``Bool.true)
    unless ← accepts defined (← Place.definedE input name (identifier name)) do
      throwError "{name}: the proof that the file defines the name is refused"
    let (other, wrong) := entries[(i + 1) % entries.size]!
    unless wrong == definition do
      unless (← evaluated (← lookupPremise name wrong)) == (false, true) do
        throwError "{name}: the definition of {other} is accepted"
  let some slot := names.find? fun name => names.contains (name ++ "_once") | throwError "the file has no cell"
  let cell := slot ++ "_once"
  unless (← evaluated (← cellsPremise slot cell)) == (true, true) do throwError "the check of the cell {cell} fails"
  unless (← evaluated (← cellsPremise cell slot)) == (false, true) do throwError "the slot {slot} passes as a cell"
  unless (← evaluated (← cellsPremise slot "no_such_name")) == (false, true) do
    throwError "a cell that the file does not define passes"

end CertiLeanTest.Certify.DefinitionPlaces
