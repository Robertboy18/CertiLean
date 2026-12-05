/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `f.codegen.total` over `Char`

`certify_codegen` states `f.codegen.total`, level (3) at Clight, for a call-free body whose
parameters or result are `Char`s: a `Char` is the scalar `.uint32 c.val` of its code point
(`Tactic.Codegen.LeanScalar.char`), the `uint32_t` of the C function, and the injectivity of its
Clight value is `Source.Claim.charValue_injective`.

* `pickChar` (a `cases` on a `Bool`) and `openGuillemet` (a constant): the call-free total;
* `isDigitChar`, `lowByte` and `sumDigits` (calls of `lean.h` functions, and of `digitValue`): the
  total of the call route, whose Lean argument of a `UInt32` parameter is the code point `c.val`
  of a `Char` argument (`Tactic.Codegen.Calls.argumentOf`);
* `isDigitBranch` (a branch on a `Char` comparison): the total of the call route, whose `Computes`
  proof splits on the comparison of the condition, which the arguments do not decide
  (`Tactic.Codegen.conditionSplit?`);
* `ows` (`Std.Http.Internal.Char.ows`, a `match` on the literals `' '` and `'\t'`): the total of
  the call route, which splits on `c.val == 32` (`Tactic.Codegen.conditionSplit?`) and, where it
  returns `decide (c.val = 9)`, on that comparison (`Tactic.Codegen.Calls.returnSplit?`); in each
  branch the `match` reduces at `c = Char.ofNat n` (`Tactic.Codegen.Calls.charLiteralEquation?`)
  or by its equations, whose overlap premises the branch hypotheses refute;
* `Std.Http.Internal.Char.quotedPairChar` (a `match` whose equations its module generated): the
  return equations of two branches (`Tactic.Codegen.Calls.returnEquation`) in an environment whose
  main module is `Std.Http.Internal.Char`, as certify proves the functions of that module, where
  Lean does not retrieve the equations of the `match` and `Tactic.Codegen.Calls.matchStep` uses
  those of the module (`Tactic.Codegen.Calls.matchEquations`).
-/

namespace LeanCodegenTest.Codegen.TotalChar

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd

/-- The first of two characters if `b` holds, the second otherwise. -/
def pickChar (b : Bool) (c d : Char) : Char := if b then c else d

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pickChar

/-- Level 3 at Clight for `pickChar`: in every runtime interface, every execution of a call of
its Clight function on the byte of `b` and the code points of `c` and `d` with a call
continuation ends, and it returns the code point of `pickChar b c d`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem pickChar.codegen.program runtime pickChar.codegen.function)
      (clightCallInputs pickChar.codegen.program runtime fun a : Bool × Char × Char =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2.1.val, .uint32 a.2.2.val])
      (clightOutputs pickChar.codegen.program runtime (fun c => scalarValue (.uint32 c.val))
        charValue_injective)
      (fun a => pickChar a.1 a.2.1 a.2.2) :=
  pickChar.codegen.total runtime

/-- The opening guillemet. -/
def openGuillemet : Char := '«'

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen openGuillemet

/-- Level 3 at Clight for `openGuillemet`: every execution of a call of its Clight function ends,
and it returns the code point of `'«'`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect
      (clightSystem openGuillemet.codegen.program runtime openGuillemet.codegen.function)
      (clightCallInputs openGuillemet.codegen.program runtime fun _ : Unit =>
        List.map scalarValue [])
      (clightOutputs openGuillemet.codegen.program runtime (fun c => scalarValue (.uint32 c.val))
        charValue_injective)
      (fun _ => openGuillemet) :=
  openGuillemet.codegen.total runtime

/--
info: 'LeanCodegenTest.Codegen.TotalChar.pickChar.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pickChar.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalChar.openGuillemet.codegen.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openGuillemet.codegen.total

/-- Whether `c` is an ASCII digit, without a branch. -/
def isDigitChar (c : Char) : Bool := c.val - 48 < 10

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen isDigitChar

/-- The low byte of the code point of `c`. -/
def lowByte (c : Char) : UInt8 := c.toUInt8

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen lowByte

/-- The value of an ASCII digit. -/
@[noinline] def digitValue (c : Char) : UInt32 := c.val - 48

/-- The sum of the values of two ASCII digits, by two calls of `digitValue`. -/
def sumDigits (c d : Char) : UInt32 := digitValue c + digitValue d

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sumDigits

/-- Whether `c` is an ASCII digit, with a branch on a comparison. -/
def isDigitBranch (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen isDigitBranch

/-- Level 3 at Clight for `isDigitChar`: in every runtime interface, every execution of a call
of its Clight function on the code point of `c` with a call continuation ends, and it returns the
byte of `isDigitChar c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem isDigitChar.codegen.program runtime isDigitChar.codegen.function)
      (clightCallInputs isDigitChar.codegen.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs isDigitChar.codegen.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => isDigitChar c) :=
  isDigitChar.codegen.total runtime

/-- Level 3 at Clight for `lowByte`: every execution of a call of its Clight function on the code
point of `c` ends, and it returns the byte `lowByte c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem lowByte.codegen.program runtime lowByte.codegen.function)
      (clightCallInputs lowByte.codegen.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs lowByte.codegen.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun c => lowByte c) :=
  lowByte.codegen.total runtime

/-- Level 3 at Clight for `sumDigits`, through two calls of `digitValue`: every execution of a
call of its Clight function on the code points of `c` and `d` ends, and it returns
`sumDigits c d`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem sumDigits.codegen.program runtime sumDigits.codegen.function)
      (clightCallInputs sumDigits.codegen.program runtime fun a : Char × Char =>
        List.map scalarValue [.uint32 a.1.val, .uint32 a.2.val])
      (clightOutputs sumDigits.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => sumDigits a.1 a.2) :=
  sumDigits.codegen.total runtime

/--
info: 'LeanCodegenTest.Codegen.TotalChar.isDigitChar.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isDigitChar.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalChar.lowByte.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lowByte.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalChar.sumDigits.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sumDigits.codegen.total

/-- Level 3 at Clight for `isDigitBranch`, through a split on the comparison of its branch: every
execution of a call of its Clight function on the code point of `c` ends, and it returns the byte
of `isDigitBranch c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem isDigitBranch.codegen.program runtime isDigitBranch.codegen.function)
      (clightCallInputs isDigitBranch.codegen.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs isDigitBranch.codegen.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => isDigitBranch c) :=
  isDigitBranch.codegen.total runtime

/--
info: 'LeanCodegenTest.Codegen.TotalChar.isDigitBranch.codegen.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDigitBranch.codegen.total

/-- Whether `c` is a space or a tab (`Std.Http.Internal.Char.ows`). -/
def ows (c : Char) : Bool := c matches ' ' | '\t'

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen ows

/-- Level 3 at Clight for `ows`, through splits on `c.val == 32` and on the returned
`decide (c.val = 9)`: every execution of a call of its Clight function on the code point of `c`
ends, and it returns the byte of `ows c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem ows.codegen.program runtime ows.codegen.function)
      (clightCallInputs ows.codegen.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs ows.codegen.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => ows c) :=
  ows.codegen.total runtime

/--
info: 'LeanCodegenTest.Codegen.TotalChar.ows.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ows.codegen.total

/-- Whether `c` is a hexadecimal digit (`Std.Http.Internal.Char.isHexDigit`): the compiler inlines
`Char.isDigit` of `Init.Data.Char.Basic` into the body. -/
@[inline] def hexDigit (c : Char) : Bool :=
  (c matches 'a' | 'b' | 'c' | 'd' | 'e' | 'f' | 'A' | 'B' | 'C' | 'D' | 'E' | 'F') ||
  Char.isDigit c

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen hexDigit

/-- Level 3 at Clight for `hexDigit`, with `Char.isDigit` unfolded in its body (`unfoldsInReturn`):
every execution of a call of its Clight function on the code point of `c` ends, and it returns the
byte of `hexDigit c`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem hexDigit.codegen.program runtime hexDigit.codegen.function)
      (clightCallInputs hexDigit.codegen.program runtime fun c : Char =>
        List.map scalarValue [.uint32 c.val])
      (clightOutputs hexDigit.codegen.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun c => hexDigit c) :=
  hexDigit.codegen.total runtime

/--
info: 'LeanCodegenTest.Codegen.TotalChar.hexDigit.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hexDigit.codegen.total

-- The return equations of `Std.Http.Internal.Char.quotedPairChar` in the branch `c.val = 9`,
-- where the body returns `decide (c.val = 9)`, and in the branch where `c.val` is neither `9` nor
-- `32`, where it returns `vchar c`, with the main module `Std.Http.Internal.Char`
-- (`certifyingEnvironment`): Lean names the equations of the `match` it would generate like those
-- of that module and does not retrieve them, `matchEquations` finds the module's three, and the
-- kernel checks both equations.
open Lean Meta Tactic.Codegen in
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
      let tabReturn ← Calls.returnEquation tab application [h, ofDecide tab h true]
      let otherReturn ← Calls.returnEquation vchar application
        [h₁, ofDecide tab h₁ false, h₂, ofDecide space h₂ false]
      for (name, proof, locals) in
          [(`tab, tabReturn, #[c, h]), (`other, otherReturn, #[c, h₁, h₂])] do
        let type ← mkForallFVars locals (← inferType proof)
        let value ← mkLambdaFVars locals proof
        addDecl (.thmDecl { name := `quotedPairCharReturn ++ name, levelParams := [], type, value })
        logInfo m!"{name}: {type}"

end LeanCodegenTest.Codegen.TotalChar
