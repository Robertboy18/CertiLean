/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# Tests for the report of the return claims

The report lists, beside the claim that it reads, the return claims of a scalar function with the
premises that it reads off each statement (`listClaims`), and these statements have no head of
`claimForm?`: `returnsForm?` (`CertiLeanCertify.Returns`) reads them. This file pins one of each
form:

* `Bool.beq.certified.returns`, a conjunction of `EndToEnd.Returns` at fixed arguments and under a
  binder `UInt8`, and `Bool.beq.certified.returnsValue`, `EndToEnd.Returns` under a binder
  `Bool × Bool`: no premise, at every runtime interface;
* `instDecidableEqNat.certified.returnsAtCalls`, `EndToEnd.ReturnsAtCalls` at
  `EndToEnd.dispatcher` under a binder of a pair of subtypes: no premise, at the dispatcher from
  every call continuation.

A binder that may be a hypothesis (one of type `True` or `Nat.le 0 0`, before the claim), one of a type
that holds a proof (`PLift False`, before the claim and inside a conjunction) and a conjunction of claims at
two scopes are not return claims: the report calls them unclassified.
-/

namespace CertiLeanTest.Certify.ReturnClaims

open Lean CertiLeanCertify

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Bool.beq

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean instDecidableEqNat
#assert_axioms instDecidableEqNat.certified.refines instDecidableEqNat.certified.total_numbers

/-- The premises and the scope that the report reads for the claim `claim` of `f`. -/
def report (f claim : Name) : CoreM (Option (Array String) × String) := do
  return claimReport (← getEnv) (f ++ `certified ++ claim)

/-- info: (some #[], "every runtime interface") -/
#guard_msgs in
#eval report `Bool.beq `returns

/-- info: (some #[], "every runtime interface") -/
#guard_msgs in
#eval report `Bool.beq `returnsValue

/-- info: (some #[], "EndToEnd.dispatcher, from every call continuation") -/
#guard_msgs in
#eval report `instDecidableEqNat `returnsAtCalls

/-- The statements of a return claim under a hypothesis (of type `True`, then `Nat.le 0 0`), of the
conjunction of two return claims at two scopes, and of a return claim under a value of `PLift False`, alone
and as the second part of a conjunction, as `returnsForm?` reads them. -/
def negatives : CoreM (List (Option (Array String × String))) := do
  let read := returnsForm? (isClaimVariable (← getEnv) `Bool.beq.certified.returnsValue)
  let statement (name : Name) : CoreM Expr := return (← getConstInfo name).type
  let returns ← statement `Bool.beq.certified.returnsValue
  let atCalls ← statement `instDecidableEqNat.certified.returnsAtCalls
  let le := mkApp2 (mkConst ``Nat.le) (mkNatLit 0) (mkNatLit 0)
  let lifted := .forallE `h (mkApp (mkConst ``PLift [0]) (mkConst ``False)) returns .default
  return [read (.forallE `h (mkConst ``True) returns .default),
    read (.forallE `h le returns .default), read (mkAnd returns atCalls), read lifted,
    read (mkAnd returns lifted)]

/-- info: [none, none, none, none, none] -/
#guard_msgs in
#eval negatives

end CertiLeanTest.Certify.ReturnClaims
