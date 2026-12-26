/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` over `Char`

`certilean` states `f.certified.total`, Lean source → C correctness, for a call-free body whose
parameters or result are `Char`s: a `Char` is the scalar `.uint32 c.val` of its code point
(`Tactic.Certify.LeanScalar.char`), the `uint32_t` of the C function, and the injectivity of its
Clight value is `Source.Claim.charValue_injective`.

* `pickChar` (a `cases` on a `Bool`) and `openGuillemet` (a constant): the call-free total;
* `isDigitChar`, `lowByte` and `sumDigits` (calls of `lean.h` functions, and of `digitValue`): the
  total of the call route, whose Lean argument of a `UInt32` parameter is the code point `c.val`
  of a `Char` argument (`Tactic.Certify.Calls.argumentOf`);
* `isDigitBranch` (a branch on a `Char` comparison): the total of the call route, whose `Computes`
  proof splits on the comparison of the condition, which the arguments do not decide
  (`Tactic.Certify.conditionSplit?`);
* `ows` (`Std.Http.Internal.Char.ows`, a `match` on the literals `' '` and `'\t'`): the total of
  the call route, which splits on `c.val == 32` (`Tactic.Certify.conditionSplit?`) and, where it
  returns `decide (c.val = 9)`, on that comparison (`Tactic.Certify.Calls.returnSplit?`); in each
  branch the `match` reduces at `c = Char.ofNat n` (`Tactic.Certify.Calls.charLiteralEquation?`)
  or by its equations, whose overlap premises the branch hypotheses refute;
* `Std.Http.Internal.Char.quotedPairChar` (a `match` whose equations its module generated): the
  return equations of two branches (`Tactic.Certify.Calls.returnEquation`) in an environment whose
  main module is `Std.Http.Internal.Char`, as certify proves the functions of that module, where
  Lean does not retrieve the equations of the `match` and `Tactic.Certify.Calls.matchStep` uses
  those of the module (`Tactic.Certify.Calls.matchEquations`).
-/

namespace CertiLeanTest.Certify.TotalChar

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-- The first of two characters if `b` holds, the second otherwise. -/
def pickChar (b : Bool) (c d : Char) : Char := if b then c else d

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickChar

/-- Lean source → C correctness for `pickChar`: in every runtime interface, every execution of a call of
its Clight function on the byte of `b` and the code points of `c` and `d` with a call
continuation ends, and it returns the code point of `pickChar b c d`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem pickChar.certified.program runtime pickChar.certified.function)
      (clightCallInputs pickChar.certified.program runtime fun a : Bool × Char × Char =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2.1.val, .uint32 a.2.2.val])
      (clightOutputs pickChar.certified.program runtime (fun c => scalarValue (.uint32 c.val))
        charValue_injective)
      (fun a => pickChar a.1 a.2.1 a.2.2) :=
  pickChar.certified.total runtime

/-- The opening guillemet. -/
def openGuillemet : Char := '«'

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean openGuillemet

/-- Lean source → C correctness for `openGuillemet`: every execution of a call of its Clight function ends,
and it returns the code point of `'«'`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect
      (clightSystem openGuillemet.certified.program runtime openGuillemet.certified.function)
      (clightCallInputs openGuillemet.certified.program runtime fun _ : Unit =>
        List.map scalarValue [])
      (clightOutputs openGuillemet.certified.program runtime (fun c => scalarValue (.uint32 c.val))
        charValue_injective)
      (fun _ => openGuillemet) :=
  openGuillemet.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalChar.pickChar.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pickChar.certified.total

/--
info: 'CertiLeanTest.Certify.TotalChar.openGuillemet.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openGuillemet.certified.total

/-- Whether `c` is an ASCII digit, without a branch. -/
def isDigitChar (c : Char) : Bool := c.val - 48 < 10

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isDigitChar

/-- The low byte of the code point of `c`. -/
def lowByte (c : Char) : UInt8 := c.toUInt8

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lowByte

/-- The value of an ASCII digit. -/
@[noinline] def digitValue (c : Char) : UInt32 := c.val - 48

/-- The sum of the values of two ASCII digits, by two calls of `digitValue`. -/
def sumDigits (c d : Char) : UInt32 := digitValue c + digitValue d

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumDigits

/-- Whether `c` is an ASCII digit, with a branch on a comparison. -/
def isDigitBranch (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isDigitBranch

/-- Lean source → C correctness for `isDigitChar`: in every runtime interface, every execution of a call
of its Clight function on the code point of `c` with a call continuation ends, and it returns the
byte of `isDigitChar c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem isDigitChar.certified.program runtime isDigitChar.certified.function)
      (clightCallInputs isDigitChar.certified.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs isDigitChar.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => isDigitChar c) :=
  isDigitChar.certified.total runtime

/-- Lean source → C correctness for `lowByte`: every execution of a call of its Clight function on the code
point of `c` ends, and it returns the byte `lowByte c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem lowByte.certified.program runtime lowByte.certified.function)
      (clightCallInputs lowByte.certified.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs lowByte.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun c => lowByte c) :=
  lowByte.certified.total runtime

/-- Lean source → C correctness for `sumDigits`, through two calls of `digitValue`: every execution of a
call of its Clight function on the code points of `c` and `d` ends, and it returns
`sumDigits c d`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem sumDigits.certified.program runtime sumDigits.certified.function)
      (clightCallInputs sumDigits.certified.program runtime fun a : Char × Char =>
        List.map scalarValue [.uint32 a.1.val, .uint32 a.2.val])
      (clightOutputs sumDigits.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => sumDigits a.1 a.2) :=
  sumDigits.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalChar.isDigitChar.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isDigitChar.certified.total

/--
info: 'CertiLeanTest.Certify.TotalChar.lowByte.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lowByte.certified.total

/--
info: 'CertiLeanTest.Certify.TotalChar.sumDigits.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sumDigits.certified.total

/-- Lean source → C correctness for `isDigitBranch`, through a split on the comparison of its branch: every
execution of a call of its Clight function on the code point of `c` ends, and it returns the byte
of `isDigitBranch c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem isDigitBranch.certified.program runtime isDigitBranch.certified.function)
      (clightCallInputs isDigitBranch.certified.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs isDigitBranch.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => isDigitBranch c) :=
  isDigitBranch.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalChar.isDigitBranch.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDigitBranch.certified.total

/-- Whether `c` is a space or a tab (`Std.Http.Internal.Char.ows`). -/
def ows (c : Char) : Bool := c matches ' ' | '\t'

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ows

/-- Lean source → C correctness for `ows`, through splits on `c.val == 32` and on the returned
`decide (c.val = 9)`: every execution of a call of its Clight function on the code point of `c`
ends, and it returns the byte of `ows c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem ows.certified.program runtime ows.certified.function)
      (clightCallInputs ows.certified.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs ows.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => ows c) :=
  ows.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalChar.ows.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ows.certified.total

/-- Whether `c` is a hexadecimal digit (`Std.Http.Internal.Char.isHexDigit`): the compiler inlines
`Char.isDigit` of `Init.Data.Char.Basic` into the body. -/
@[inline] def hexDigit (c : Char) : Bool :=
  (c matches 'a' | 'b' | 'c' | 'd' | 'e' | 'f' | 'A' | 'B' | 'C' | 'D' | 'E' | 'F') ||
  Char.isDigit c

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hexDigit

/-- Lean source → C correctness for `hexDigit`, with `Char.isDigit` unfolded in its body (`unfoldsInReturn`):
every execution of a call of its Clight function on the code point of `c` ends, and it returns the
byte of `hexDigit c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem hexDigit.certified.program runtime hexDigit.certified.function)
      (clightCallInputs hexDigit.certified.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs hexDigit.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => hexDigit c) :=
  hexDigit.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalChar.hexDigit.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hexDigit.certified.total

-- The return equations of `Std.Http.Internal.Char.quotedPairChar` in the branch `c.val = 9`,
-- where the body returns `decide (c.val = 9)`, and in the branch where `c.val` is neither `9` nor
-- `32`, where it returns `vchar c`, with the main module `Std.Http.Internal.Char`
-- (`certifyingEnvironment`): Lean names the equations of the `match` it would generate like those
-- of that module and does not retrieve them, `matchEquations` finds the module's three, and the
-- kernel checks both equations.
open Lean Meta Tactic.Certify in
/--
info: Match.getEquationsFor: failed to retrieve match equations for `Std.Http.Internal.Char.quotedPairChar.match_1` after realization
---
info: matchEquations: 3 equations
---
info: tab: ∀ (c : Char),
  decide (c.val = 9) = true →
    decide (c.val = 9) =
      ((match c with
        | '\t' => true
        | ' ' => true
        | x => false) ||
        decide (c ≥ '!' ∧ c ≤ '~'))
---
info: other: ∀ (c : Char),
  decide (c.val = 9) = false →
    decide (c.val = 32) = false →
      decide (c ≥ '!' ∧ c ≤ '~') =
        ((match c with
          | '\t' => true
          | ' ' => true
          | x => false) ||
          decide (c ≥ '!' ∧ c ≤ '~'))
-/
#guard_msgs in
run_meta withoutModifyingEnv do
  modifyEnv (·.setMainModule `Std.Http.Internal.Char)
  let matcher := ``Std.Http.Internal.Char.quotedPairChar.match_1
  try discard <| Match.getEquationsFor matcher
  catch error => logInfo m!"Match.getEquationsFor: {error.toMessageData}"
  logInfo m!"matchEquations: {(← Calls.matchEquations matcher).size} equations"
  withLocalDeclD `c (mkConst ``Char) fun c => do
    let code (n : Nat) : MetaM Expr := do
      mkDecide (← mkEq (mkApp (mkConst ``Char.val) c) (← mkNumeral (mkConst ``UInt32) n))
    let ofDecide (d h : Expr) (value : Bool) : Expr :=
      mkApp3 (mkConst (if value then ``of_decide_eq_true else ``of_decide_eq_false))
        (d.getArg! 0) (d.getArg! 1) h
    let tab ← code 9
    let space ← code 32
    let application := mkApp (mkConst ``Std.Http.Internal.Char.quotedPairChar) c
    let vchar ← deltaExpand (mkApp (mkConst ``Std.Http.Internal.Char.vchar) c)
      (· == ``Std.Http.Internal.Char.vchar)
    withLocalDeclD `h (← mkEq tab (toExpr true)) fun h => do
    withLocalDeclD `h₁ (← mkEq tab (toExpr false)) fun h₁ => do
    withLocalDeclD `h₂ (← mkEq space (toExpr false)) fun h₂ => do
      let truths (facts : List Expr) : MetaM Calls.Truths := do
        (← Calls.Truths.start).assume facts
      let tabReturn ← Calls.returnEquation tab application
        (← truths [h, ofDecide tab h true])
      let otherReturn ← Calls.returnEquation vchar application
        (← truths [h₁, ofDecide tab h₁ false, h₂, ofDecide space h₂ false])
      for (name, proof, locals) in
          [(`tab, tabReturn, #[c, h]), (`other, otherReturn, #[c, h₁, h₂])] do
        let type ← mkForallFVars locals (← inferType proof)
        let value ← mkLambdaFVars locals proof
        addDecl (.thmDecl { name := `quotedPairCharReturn ++ name, levelParams := [], type, value })
        logInfo m!"{name}: {type}"

end CertiLeanTest.Certify.TotalChar
