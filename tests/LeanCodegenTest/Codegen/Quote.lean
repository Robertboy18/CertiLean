/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Compiler.LCNF.PhaseExt
import Lean.Meta.Check
import Lean.Meta.Eval
import LeanCodegen.Tactic.Quote.LCNF

/-!
# Tests for the impure LCNF quoter

Each test quotes the impure declaration Lean's compiler stores for a small
definition, type-checks the quotation, evaluates it, and compares the result
with the stored declaration. The definitions cover `let`, constructors,
projections, `cases`, join points and reference counting instructions.
-/

namespace LeanCodegen.Tactic.QuoteTests

open Lean Meta
open Lean.Compiler.LCNF
open LeanCodegen.Tactic.Quote

/-- `true` when quoting the stored impure declaration of `name` round-trips. -/
def roundTrip (name : Name) : MetaM Bool := do
  let some declaration ← getLocalImpureDecl? name
    | throwError "no impure declaration is stored for {name}"
  let quoted ← match quoteDecl declaration with
    | .ok quoted => pure quoted
    | .error message => throwError "cannot quote {message}"
  check quoted
  let type := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
  unless ← isDefEq (← inferType quoted) type do
    throwError "the quotation has the wrong type"
  let back ← unsafe evalExpr (Decl .impure) type quoted
  return back == declaration

/-- A selection between two arguments. -/
def pick (choice : Bool) (left right : Nat) : Nat := if choice then left else right

/-- The sum of a pair's components. -/
def pairSum (pair : Nat × Nat) : Nat := pair.1 + pair.2

/-- An optional value with a default. -/
def valueOr (value : Option UInt32) : UInt32 := value.getD 7

/-- A shared intermediate result, compiled to a join point. -/
def square (n : Nat) : Nat :=
  let r := if n == 0 then 1 else n + 2
  r * r

/-- A string literal and a constructor. -/
def tagged (n : Nat) : String × Nat := ("tag", n)

/-- info: true -/
#guard_msgs in
#eval roundTrip ``pick

/-- info: true -/
#guard_msgs in
#eval roundTrip ``pairSum

/-- info: true -/
#guard_msgs in
#eval roundTrip ``valueOr

/-- info: true -/
#guard_msgs in
#eval roundTrip ``square

/-- info: true -/
#guard_msgs in
#eval roundTrip ``tagged

/-- A metavariable in a type is reported, not quoted. -/
def quoteMetavariable : MetaM String := do
  let type ← mkFreshTypeMVar
  return match quoteExpr type with
    | .ok _ => "quoted"
    | .error message => message

/-- info: "a metavariable in an LCNF type" -/
#guard_msgs in
#eval quoteMetavariable

end LeanCodegen.Tactic.QuoteTests
