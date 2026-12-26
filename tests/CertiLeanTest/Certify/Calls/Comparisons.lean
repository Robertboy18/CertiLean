/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# Chains of comparisons on the call route

* `letterLike`, a copy of `Lean.isLetterLike`, is a chain of `&&` and `||` of comparisons of the
  code point, which the compiler joins in join points: the call route splits on the comparisons,
  rewrites each by the truth values of the comparisons before it, and closes the branches that
  these exclude by `False.elim`, also by two bounds on the code point
  (`Tactic.Certify.Truths.assume`); `fieldByte` compares `Char.ofUInt8 b`, whose code point is
  `b.toUInt32`; `identMark` compares by `==`, which is `decide` of `=`; `identRest`, as
  `Lean.isIdRest`, splits on the `Bool` results of the calls of `letterLike` and `subscriptAlnum`
  (`Tactic.Certify.Context.boolTruth?`); their totals are total correctness;
* `subscriptRest` returns the result of the call of `subscriptAlnum` after a call of
  `lowSubscript`, whose comparisons begin the body of `subscriptAlnum`: the call route proves
  that the result of the call is its body rewritten by the truth values of the branch
  (`Tactic.Certify.Context.callEquation?`);
* the call route does not take `byteSubscript`, which returns the result of the call of
  `lowSubscript` at `Char.ofUInt8 b`, a byte that the C file converts to a code point; the joined
  module route (the join route with call `let`s, at callees of the same C file) certifies it;
* `pickSubscript`, `lowOrOther` and `wideMask` are bodies of the callee route whose search
  leaves a hole at a call (of `lowSubscript`, or of `wideMask._redArg`, the body without the
  unused parameter, with two join points): they go on to the call route
  (`Tactic.Certify.certifyRecordedCostingWithRoots`), which certifies them, and their totals are
  total correctness;
* the call route does not take `byteRest`, which calls `subscriptAlnum` at
  `Char.ofUInt8 c.toUInt8`; after it, the joined module route with `byteRest` of the line route
  (`Tactic.Certify.JoinedModule.certify`), for a module with a member whose body declares a join
  point, certifies it;
* `nestedTests` is a chain of twelve nested tests whose branches compute with the argument: the
  branches share the body of the function and the rules of the truth values around them, and
  `simp` tries on a condition only the rules of that condition (`Tactic.Certify.Calls.addTruth`).
-/

namespace CertiLeanTest.Certify.Calls

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-! ## Chains of comparisons, joined in join points -/

/-- Whether the code point of `c` is in one of eight ranges, three of them with holes: a copy of
`Lean.isLetterLike`. The compiler joins the `&&` and `||` of its comparisons in join points, and
the C file jumps to them with the truth value computed so far. -/
def letterLike (c : Char) : Bool :=
  (0x3b1  ≤ c.val && c.val ≤ 0x3c9 && c.val ≠ 0x3bb) ||
  (0x391  ≤ c.val && c.val ≤ 0x3A9 && c.val ≠ 0x3A0 && c.val ≠ 0x3A3) ||
  (0x3ca  ≤ c.val && c.val ≤ 0x3fb) ||
  (0x1f00 ≤ c.val && c.val ≤ 0x1ffe) ||
  (0x2100 ≤ c.val && c.val ≤ 0x214f) ||
  (0x1d49c ≤ c.val && c.val ≤ 0x1d59f) ||
  (0x00c0 ≤ c.val && c.val ≤ 0x00ff && c.val ≠ 0x00d7 && c.val ≠ 0x00f7) ||
  (0x0100 ≤ c.val && c.val ≤ 0x017f)

-- The call route certifies `letterLike`: it splits on the comparisons, rewrites each by the truth
-- values of the comparisons before it, and closes by `False.elim` each branch that these exclude,
-- by `simp` (`c.val = 0x3bb` with `¬ 0x3b1 ≤ c.val`) or by two bounds on `c.val.toNat`
-- (`0x3c9 < c.val` with `c.val ≤ 0x3A9`) (`Tactic.Certify.Truths.assume`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? letterLike

/-- Lean source → C correctness for `letterLike`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem letterLike.certified.program runtime letterLike.certified.function)
      (clightCallInputs letterLike.certified.program runtime fun a : Char =>
        List.map scalarValue [.uint32 a.val])
      (clightOutputs letterLike.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      (fun a => letterLike a) :=
  letterLike.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.letterLike.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms letterLike.certified.total

/-- Whether the byte `b`, as a character, is visible or a space or a tab: a copy of the field
content class of the HTTP parser of `Std`, on the character `Char.ofUInt8 b`. -/
def fieldByte (b : UInt8) : Bool :=
  let c := Char.ofUInt8 b
  (c ≥ '!' ∧ c ≤ '~') || (c matches ' ' | '\t')

-- The call route certifies `fieldByte`: the code point `(Char.ofUInt8 b).val` of its comparisons
-- is the word `b.toUInt32` that the C file compares (`Tactic.Certify.Truths.start`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? fieldByte

/-- info: 'CertiLeanTest.Certify.Calls.fieldByte.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fieldByte.certified.total

/-- Whether `c` is a letter, a digit or one of four marks: the comparisons of `Char.isAlphanum`,
then four comparisons by `=` and `==`, as in `Lean.isIdRest`. -/
def identMark (c : Char) : Bool := c.isAlphanum || c = '_' || c = '\'' || c == '!' || c == '?'

-- The call route certifies `identMark`: `c == '!'` is `decide (c = '!')`, which the truth value of
-- the comparison `c.val = 33` of the C file decides (`Tactic.Certify.conditionLemmas`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? identMark

/-- info: 'CertiLeanTest.Certify.Calls.identMark.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identMark.certified.total

/-- Whether the code point of `c` is a subscript letter or digit: a copy of
`Lean.isSubScriptAlnum`. -/
def subscriptAlnum (c : Char) : Bool :=
  (0x2080 ≤ c.val && c.val ≤ 0x2089) ||
  (0x2090 ≤ c.val && c.val ≤ 0x209c) ||
  (0x1d62 ≤ c.val && c.val ≤ 0x1d6a) ||
  c.val == 0x2c7c

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subscriptAlnum

/-- The comparisons of `Char.isAlphanum`, then the calls of `letterLike` and `subscriptAlnum`, as
in `Lean.isIdRest`. -/
def identRest (c : Char) : Bool := c.isAlphanum || letterLike c || subscriptAlnum c

-- The call route certifies `identRest`: the C file tests the byte of the result of the call of
-- `letterLike`, and the route splits on that `Bool`; in each branch its truth value also holds
-- for the body of `letterLike`, which the return equation unfolds, rewritten by the truth values
-- before it (`Tactic.Certify.Context.boolTruth?`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? identRest

/-- info: 'CertiLeanTest.Certify.Calls.identRest.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms identRest.certified.total

/-- Whether the code point of `c` is a subscript digit: the first two comparisons of
`subscriptAlnum`. -/
def lowSubscript (c : Char) : Bool := 0x2080 ≤ c.val && c.val ≤ 0x2089

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lowSubscript

/-- The comparisons of `Char.isAlphanum`, then the calls of `lowSubscript` and `subscriptAlnum`. -/
def subscriptRest (c : Char) : Bool := c.isAlphanum || lowSubscript c || subscriptAlnum c

-- The call route certifies `subscriptRest`. In the branch where `lowSubscript c` is `false`, that
-- truth value rewrites the first comparisons of the body of `subscriptAlnum` in the body that the
-- return equation unfolds, while the C file returns the result of the call of `subscriptAlnum`
-- itself: the route proves that this result is the body of `subscriptAlnum` rewritten by the same
-- truth values (`Tactic.Certify.Context.callEquation?`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? subscriptRest

/-- info: 'CertiLeanTest.Certify.Calls.subscriptRest.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subscriptRest.certified.total

/-- The comparisons of `Char.isAlphanum`, then the call of `lowSubscript` at the character of the
byte `b`. -/
def byteSubscript (c : Char) (b : UInt8) : Bool := c.isAlphanum || lowSubscript (Char.ofUInt8 b)

/-- Logs the phase of the rejection of `f` and the first line of the reason of the call route in
it, or the fragment of the certificate of `f`; the environment stays as before. -/
def callsReasonOf (f : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM (Tactic.Certify.certifyDeclaration f).run
  Lean.setEnv saved
  match result with
  | .ok certified => Lean.logInfo m!"{certified.fragment}: certified"
  | .error rejection =>
    let line := (rejection.reason.splitOn "\n").find? (·.startsWith "  calls:")
    Lean.logInfo m!"{rejection.phase}: calls:{((line.getD "").splitOn "  calls:").getD 1 ""}"

-- The call route does not take `byteSubscript`, which returns the result of the call of
-- `lowSubscript` at `Char.ofUInt8 b`, while the C file calls it at the code point
-- `UInt8.toUInt32 b`: that route stops at the first comparison of `Char.isAlphanum`. The joined
-- module route (the join route with call `let`s, at callees of the same C file) certifies it.
/-- info: joinCalls: certified -/
#guard_msgs (drop warning, all) in
#eval callsReasonOf ``byteSubscript

/-! ## Holes of the search at calls

The search of the callee route has no case for the call of a function of the C file: a body whose
search leaves a hole at such a call goes on to the call route. -/

/-- Whether the code point of `c` is a subscript digit, by a `match` on the code point. -/
def matchLow (c : Char) : Bool := match c.val with
  | 0x2080 => true
  | v => 0x2081 ≤ v && v ≤ 0x2089

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean matchLow

/-- The result of the call of `subscriptAlnum` or of `matchLow`, by the result of the call of
`lowSubscript`. -/
def pickSubscript (c : Char) : Bool := if lowSubscript c then subscriptAlnum c else matchLow c

-- The search of the callee route leaves a hole at the call of `lowSubscript`; the call route
-- certifies the body.
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? pickSubscript

/-- info: 'CertiLeanTest.Certify.Calls.pickSubscript.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pickSubscript.certified.total

/-- The result of the call of `lowSubscript`, or the negation of the result of the call of
`subscriptAlnum`. -/
def lowOrOther (c : Char) : Bool := lowSubscript c || !subscriptAlnum c

/-- info: calls: a total over every runtime interface -/
#guard_msgs (drop warning, all) in
#eval verdictOf ``lowOrOther

/-- A disjunction of two words chosen by comparisons of `x`; the parameter `b` is unused, so the
compiled body is the call of `wideMask._redArg` on `x`. -/
def wideMask (_b : Bool) (x : UInt16) : UInt64 :=
  (if x < 100 then 200 else 0xFFFFFFFFFFFFFFFF) ||| (if x < 7 then 1 else 0)

-- The search of the callee route leaves a hole at the call of `wideMask._redArg`; the call route
-- certifies the body, with the body of `wideMask._redArg` as its callee.
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? wideMask

/-- info: 'CertiLeanTest.Certify.Calls.wideMask.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wideMask.certified.total

/-- The result of the call of `lowSubscript`, or of the call of `subscriptAlnum` at the character
of the low byte of `c`. -/
def byteRest (c : Char) : Bool := lowSubscript c || subscriptAlnum (Char.ofUInt8 c.toUInt8)

-- The call route does not take `byteRest` (the call at a character of a byte, as in
-- `byteSubscript`); after it, the joined module route with `byteRest` of the line route certifies
-- the module of `byteRest`.
/-- info: line: certified -/
#guard_msgs (drop warning, all) in
#eval callsReasonOf ``byteRest

/-! ## Nested tests -/

-- Each truth value is found by all of the left side of its equation (`Tactic.Certify.Calls.addTruth`):
-- below the forty truth values `x ≠ 1`, …, `x ≠ 40`, `simp` tries on the condition `x = 3` the
-- equation of `x ≠ 3` and the lemma on `a = a`, and on the condition `x = 41` that lemma alone.
/--
info: x = 3: 2
---
info: x = 41: 1
-/
#guard_msgs in
open Lean Meta Tactic.Certify.Calls in
run_meta withLocalDeclD `x (mkConst ``UInt32) fun x => do
  let test (v : Nat) : MetaM Expr := do mkEq x (← mkNumeral (mkConst ``UInt32) v)
  let rec below : Nat → Truths → MetaM Unit
    | 0, truths => do
      for v in [3, 41] do
        logInfo m!"x = {v}: {(← truths.theorems.post.getMatch (← test v)).size}"
    | v + 1, truths => do
      withLocalDeclD `h (mkNot (← test (v + 1))) fun h => do below v (← truths.assume [h])
  below 40 (← Truths.start)

/-- Twelve nested tests; the branches compute with the argument, so each one asks for the body of
the function under its truth values. -/
def nestedTests (x : UInt32) : UInt32 :=
  if x < 10 then x + 1 else
  if x < 20 then x * 3 else
  if x < 30 then x ^^^ 5 else
  if x < 40 then x - 7 else
  if x < 50 then x ||| 9 else
  if x < 60 then x + 11 else
  if x = 63 then x * 13 else
  if x = 65 then x ^^^ 15 else
  if x = 67 then x - 17 else
  if x < 80 then x ||| 19 else
  if x < 90 then x &&& 21 else
  if x < 99 then x + 23 else x

-- The branches share the unfolded body of `nestedTests` and the rules of the truth values around
-- them (`Tactic.Certify.Calls.RewrittenCell`, `Tactic.Certify.Calls.Truths`).
/--
info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound]
---
info: calls: a total over every runtime interface
-/
#guard_msgs (drop warning, all) in
certilean? nestedTests

end CertiLeanTest.Certify.Calls
