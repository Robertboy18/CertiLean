/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `f.codegen.total` at `Nat` parameters

`certify_codegen` states `f.codegen.total` in every runtime interface for a function of the callee
route whose parameters are `Nat` values and scalars and whose result is a scalar
(`Tactic.Codegen.calleeNatTotalTheorem?`,
`EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates`): every execution of a
call of the Clight function on the tagged words of `Nat` values below `2 ^ 63` and the words of
the scalars ends, and every outcome is the word of the value of the function.

* `ignoreNat : Nat → Bool`, `byteNat : UInt8 → Nat → Bool → UInt8`, `wordNat : UInt64 → Nat →
  UInt16` and `twoNat : Bool → Nat → Nat → UInt32`: a `total` in every runtime interface;
* `xorNat : UInt16 → Nat → UInt16` and `ltNat : UInt32 → Nat → Bool`, whose Clight functions call
  the header-table functions `lean_uint16_xor` and `lean_uint32_dec_lt`: a `total` in every
  runtime interface;
* `ltSelfBranch : UInt16 → Nat → Bool` (an `if` whose branches are both `x < x`, which the
  compiler folds to one `lean_uint16_dec_lt x x`) and `sizeEq : Nat → Bool` (`(200 : USize) == 7`):
  a `total` in every runtime interface, by the readback equation rewritten with
  `Tactic.Codegen.comparisonLemmas` (`Tactic.Codegen.comparedLeaf`);
* `natZero : Nat → Bool` (`n == 0`, which calls `lean_nat_dec_eq`): no `total`, with the reason
  of the callee route (its refinement is not of the callee or line route).
-/

namespace LeanCodegenTest.Codegen.TotalNatParam

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd

/-- `true`, ignoring a natural number. -/
def ignoreNat (_ : Nat) : Bool := true

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen ignoreNat

/-- The byte `1`, ignoring a byte, a natural number and a `Bool`. -/
def byteNat (_ : UInt8) (_ : Nat) (_ : Bool) : UInt8 := 1

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen byteNat

/-- The 16-bit word `0`, ignoring a 64-bit word and a natural number. -/
def wordNat (_ : UInt64) (_ : Nat) : UInt16 := 0

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen wordNat

/-- The 32-bit word `2 ^ 32 - 1`, after two dead bindings, ignoring two natural numbers. -/
def twoNat (x0 : Bool) (_ : Nat) (_ : Nat) : UInt32 :=
  let _y1 : Bool := x0
  let _y2 : UInt64 := if true then 1 else 1
  4294967295

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen twoNat

#check @ignoreNat.codegen.total
#check @byteNat.codegen.total
#check @wordNat.codegen.total
#check @twoNat.codegen.total

/-- `x ^^^ x`, ignoring a natural number: the Clight function calls `lean_uint16_xor`. -/
def xorNat (x : UInt16) (_ : Nat) : UInt16 := x ^^^ x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen xorNat

/-- `x < x`, ignoring a natural number: the Clight function calls `lean_uint32_dec_lt`. -/
def ltNat (x : UInt32) (_ : Nat) : Bool := x < x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen ltNat

#check @xorNat.codegen.total
#check @ltNat.codegen.total

/-- `x < x` in both branches of an `if` on `x < x ^^^ 65535`, ignoring a natural number: the
compiler folds the `if`, and the Clight function calls `lean_uint16_dec_lt` on `x` and `x`. -/
def ltSelfBranch (x : UInt16) (_ : Nat) : Bool :=
  if x < (x ^^^ 65535) then (x < x : Bool) else (x < x : Bool)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen ltSelfBranch

/-- The machine word `200`, ignoring a 64-bit word and a natural number. -/
def size200 (_ : UInt64) (_ : Nat) : USize := 200

/-- Whether `size200 1 (2 ^ 70)` is `7`, ignoring a natural number. -/
def sizeEq (_ : Nat) : Bool := size200 1 1180591620717411303424 == 7

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen sizeEq

#check @ltSelfBranch.codegen.total
#check @sizeEq.codegen.total

/-- Whether a natural number is `0`: the body compares the `Nat` by `lean_nat_dec_eq`. -/
def natZero (n : Nat) : Bool := n == 0

-- `natZero` has no `total`, and the reason of the callee route at its `Nat` parameter: its Clight
-- function calls `lean_nat_dec_eq`, and its refinement is not of the callee or line route.
/--
info: the callee route, a Nat parameter or result: the refinement is not of the callee or line route (the route at every runtime interface takes `Closing.Input.CalleeReady.callRefines` or `Closing.Input.LineCalleeReady.callRefines` of a body validation, or their forms `callRefines_linked`)
-/
#guard_msgs (drop warning, all) in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM
    (Tactic.Codegen.certifyDeclaration ``natZero).run
  Lean.setEnv saved
  match result with
  | .ok certified => Lean.logInfo m!"{certified.totalReason?.getD "a total"}"
  | .error rejection => Lean.logInfo m!"{rejection.phase}: {rejection.reason}"

end LeanCodegenTest.Codegen.TotalNatParam
