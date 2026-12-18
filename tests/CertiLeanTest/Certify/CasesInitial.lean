/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim

/-!
# Object once reads in the arms of a byte `cases`

`boolInt b` is `1` or `0` as an `Int`. The compiler extracts each `Int` literal into a closed term
whose body is a small `Int` literal (`EndToEnd.intLiteral?`), and the body of `boolInt` is a `cases`
on the byte local `b` whose arms read the two closed terms through their object once cells
(`lean_obj_once`). certify states `refines_initial_nested`, the principal claim
(`EndToEnd.OnceObjectNestedRefines` at depth 1, `Tactic.Certify.Once.addCasesClaim`): from
the initial memory of the program, at every map of names to stored values whose values at the two
cells are objects of their IR types, the C body of `boolInt` refines its LCNF body with no other
premise. The example checks its statement and its classification by the claim report. The body
of `intTriple` reads two closed terms at its head with no `cases`, a tree of one leaf.

`Sig.toInt32` maps the four constructors of an enumeration to `Int32` literals. Its body is a
`cases` on the byte of its argument whose arms read scalar once cells (`Int32.ofNat` of a literal).
certify states `refines_initial_closed` (`EndToEnd.OnceInitialRefines`): from the initial memory of
the program, the C body refines its LCNF body with the values that the initializers of the cells
compute, with no premise.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.CasesInitial

/-- `1` at `true` and `0` at `false`, as an `Int`. -/
def boolInt (b : Bool) : Int := if b then 1 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean boolInt

/- `refines_initial_nested` of `boolInt` has no binder: its statement is `OnceObjectNestedRefines`
of the program at depth 1, and its premise on the stored values names both cells. -/
run_meta do
  let info ← getConstInfo ``boolInt.certified.refines_initial_nested
  let type := info.type.consumeMData
  unless type.isAppOfArity ``OnceObjectNestedRefines 9 do
    throwError "unexpected statement of refines_initial_nested: {type}"
  unless type.getArg! 1 == mkNatLit 1 do
    throwError "refines_initial_nested is not at depth 1: {type.getArg! 1}"
  let types ← Meta.whnfD (type.getArg! 2)
  let some (_, entries) := types.listLit? | throwError "no list of types: {types}"
  unless entries.length == 2 do throwError "the premise names {entries.length} cells"
  let env ← getEnv
  let some claim := CertiLeanCertify.claimForm? env type | throwError "unclassified cases claim"
  unless claim.premises == #["stored values at the declared once cells are objects of their IR types"] &&
      claim.scope.contains "at depth 1, from the initial memory" do
    throwError "incorrect cases once-object premises {claim.premises} or scope {claim.scope}"

/-- The triple `(1, 2, x)`: its body reads the closed terms of `1` and `2`, one after the other, with
no `cases`. -/
def intTriple (x : Int) : Int × Int × Int := (1, 2, x)

set_option maxHeartbeats 400000 in
certilean intTriple

/- `refines_initial_nested` of `intTriple`: a tree of one leaf with two object once reads. -/
run_meta do
  let type := (← getConstInfo ``intTriple.certified.refines_initial_nested).type.consumeMData
  unless type.isAppOfArity ``OnceObjectNestedRefines 9 && type.getArg! 1 == mkNatLit 1 do
    throwError "unexpected statement of refines_initial_nested: {type}"
  let types ← Meta.whnfD (type.getArg! 2)
  let some (_, entries) := types.listLit? | throwError "no list of types: {types}"
  unless entries.length == 2 do throwError "the premise names {entries.length} cells"

/-- Four constructors, as a byte. -/
inductive Sig
  | a | b | c | d

/-- An `Int32` literal at each constructor. -/
def Sig.toInt32 : Sig → Int32
  | .a => 1 | .b => 2 | .c => 15 | .d => 9

set_option maxHeartbeats 400000 in
certilean Sig.toInt32

/- `refines_initial_closed` of `Sig.toInt32` is `OnceInitialRefines` of the program with no binder,
and the claim report classifies it with no premise. -/
run_meta do
  let type := (← getConstInfo ``Sig.toInt32.certified.refines_initial_closed).type.consumeMData
  unless type.isAppOfArity ``OnceInitialRefines 5 do
    throwError "unexpected statement of refines_initial_closed: {type}"
  let some claim := CertiLeanCertify.claimForm? (← getEnv) type
    | throwError "unclassified scalar cases claim"
  unless claim.premises.isEmpty do
    throwError "premises {claim.premises} at the scalar cases claim"

end CertiLeanTest.Certify.CasesInitial
