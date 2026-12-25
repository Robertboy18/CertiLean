/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` through a callee `g._redArg`

`Compiler.LCNF.Decl.reduceArity` compiles a definition `g` whose body does not use some of its
parameters to the auxiliary `g._redArg` without them, which is no declaration, and `g` to a call
of it. The call route takes the auxiliary as the node of the Lean function that applies `g` to
the kept parameters and to `default` at each dropped one
(`Tactic.Certify.reducedAuxiliarySignature?`); the kernel checks that function against the Clight
body of the auxiliary, and the value of each caller against `g`.

* `ignoreRest` (a call of its own `ignoreRest._redArg`, which drops `_b` and `_w`): the total of
  the call route;
* `callIgnore` (a call of `ignoreRest._redArg`, after the compiler inlines `ignoreRest`): the
  total of the call route;
* `callPred` (a call of `predPos._redArg`, which drops the proof `_h : x ≠ 0`): no total, since the
  dropped parameter has no `Inhabited` instance; the line route certifies it by compiler IR → C refinement;
* `branchRest` (a call of its own `branchRest._redArg`, which drops `_b` and branches on `x == 7`):
  the total of the call route, whose `Computes` proof of the auxiliary splits on the comparison of
  the condition (`Tactic.Certify.conditionSplit?`);
* `sizeRest` (a call of its own `sizeRest._redArg`, which drops `_w` and returns the `USize`
  literals `7` and `1` in the branches of `x == 7` and `x == 1`) and `wideRest` (the same with
  `_b`, returning `4294967295`, a `long` constant of C cast to `unsigned int`, when `x ≠ 1`): the
  total of the call route, whose returned literal in a branch is the Lean numeral along
  `USize.toUInt64_ofNat` and the low 32 bits of the `long` constant
  (`Tactic.Certify.Calls.literalLean?`, `Tactic.Certify.Calls.literalInt?`).
-/

namespace CertiLeanTest.Certify.TotalRedArg

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-- The successor of `x`; the body does not use `_b` and `_w`. -/
def ignoreRest (_b : Bool) (x : UInt8) (_w : USize) : UInt8 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ignoreRest

/-- Lean source → C correctness for `ignoreRest`: in every runtime interface, every execution of a call of
its Clight function on the byte of `_b`, `x` and `_w` with a call continuation ends, and it
returns `ignoreRest _b x _w`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem ignoreRest.certified.program runtime ignoreRest.certified.function)
      (clightCallInputs ignoreRest.certified.program runtime fun a : Bool × UInt8 × USize =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2.1, .usize a.2.2.toUInt64])
      (clightOutputs ignoreRest.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => ignoreRest a.1 a.2.1 a.2.2) :=
  ignoreRest.certified.total runtime

/-- `ignoreRest true x 7 + 2`, a call of `ignoreRest._redArg`. -/
def callIgnore (x : UInt8) : UInt8 := ignoreRest true x 7 + 2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callIgnore

/-- Lean source → C correctness for `callIgnore`: every execution of a call of its Clight function on the
byte `x` ends, and it returns `callIgnore x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem callIgnore.certified.program runtime callIgnore.certified.function)
      (clightCallInputs callIgnore.certified.program runtime fun x : UInt8 =>
        List.map scalarValue [.uint8 x])
      (clightOutputs callIgnore.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun x => callIgnore x) :=
  callIgnore.certified.total runtime

/--
info: ignoreRest.certified.total : ∀ (runtime : CompCert.V318.Concrete.Runtime.Interface),
  TotalCorrect (clightSystem ignoreRest.certified.program runtime ignoreRest.certified.function)
    (clightCallInputs ignoreRest.certified.program runtime fun a =>
      List.map scalarValue
        [Runtime.Scalar.uint8 a.fst.toUInt8, Runtime.Scalar.uint8 a.snd.fst, Runtime.Scalar.usize a.snd.snd.toUInt64])
    (clightOutputs ignoreRest.certified.program runtime (fun b => scalarValue (Runtime.Scalar.uint8 b))
      uint8Value_injective)
    fun a => ignoreRest a.fst a.snd.fst a.snd.snd
-/
#guard_msgs in
#check @ignoreRest.certified.total

/--
info: callIgnore.certified.total : ∀ (runtime : CompCert.V318.Concrete.Runtime.Interface),
  TotalCorrect (clightSystem callIgnore.certified.program runtime callIgnore.certified.function)
    (clightCallInputs callIgnore.certified.program runtime fun a => List.map scalarValue [Runtime.Scalar.uint8 a])
    (clightOutputs callIgnore.certified.program runtime (fun b => scalarValue (Runtime.Scalar.uint8 b))
      uint8Value_injective)
    fun a => callIgnore a
-/
#guard_msgs in
#check @callIgnore.certified.total

/-- The predecessor of `x`; the body does not use the proof `_h`. -/
def predPos (x : UInt8) (_h : x ≠ 0) : UInt8 := x - 1

/-- `predPos x h + 3` when `x` is not zero, a call of `predPos._redArg`, and `0` otherwise. -/
def callPred (x : UInt8) : UInt8 := if h : x ≠ 0 then predPos x h + 3 else 0

-- `callPred` is certified by compiler IR → C refinement on the line route without a `total`: the auxiliary
-- `predPos._redArg` drops `_h`, whose type `x ≠ 0` has no `Inhabited` instance, so the call route
-- has no Lean function for it.
/--
info: line: calls: the callee CertiLeanTest.Certify.TotalRedArg.predPos._redArg: the parameter _h of CertiLeanTest.Certify.TotalRedArg.predPos, which CertiLeanTest.Certify.TotalRedArg.predPos._redArg drops, has no Inhabited instance
-/
#guard_msgs (drop warning, all) in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM
    (Tactic.Certify.certifyDeclaration ``callPred).run
  Lean.setEnv saved
  match result with
  | .ok certified =>
    Lean.logInfo m!"{certified.fragment}: {certified.totalReason?.getD "a total"}"
  | .error rejection => Lean.logInfo m!"{rejection.phase}: {rejection.reason}"

/--
info: 'CertiLeanTest.Certify.TotalRedArg.ignoreRest.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ignoreRest.certified.total

/--
info: 'CertiLeanTest.Certify.TotalRedArg.callIgnore.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms callIgnore.certified.total

/-- `1` if `x` is `7` and `7` otherwise; the body does not use `_b`. -/
def branchRest (_b : Bool) (x : UInt16) : UInt32 := if x == 7 then 1 else 7

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean branchRest

/-- Lean source → C correctness for `branchRest`, through a split on `x == 7` in the auxiliary
`branchRest._redArg`: every execution of a call of its Clight function on the byte of `_b` and
`x` ends, and it returns `branchRest _b x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem branchRest.certified.program runtime branchRest.certified.function)
      (clightCallInputs branchRest.certified.program runtime fun a : Bool × UInt16 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint16 a.2])
      (clightOutputs branchRest.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => branchRest a.1 a.2) :=
  branchRest.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalRedArg.branchRest.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms branchRest.certified.total

/-- `7` if `x` is `7` or `1` and `1` otherwise; the body does not use `_w`. -/
def sizeRest (_w : UInt32) (x : UInt16) : USize := if x == 7 then 7 else if x == 1 then 7 else 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeRest

/-- Lean source → C correctness for `sizeRest`, through splits on `x == 7` and `x == 1` in the auxiliary
`sizeRest._redArg`, whose returned `USize` literals go along `USize.toUInt64_ofNat`: every
execution of a call of its Clight function on the words of `_w` and `x` ends, and it returns
`sizeRest _w x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem sizeRest.certified.program runtime sizeRest.certified.function)
      (clightCallInputs sizeRest.certified.program runtime fun a : UInt32 × UInt16 =>
        List.map scalarValue [.uint32 a.1, .uint16 a.2])
      (clightOutputs sizeRest.certified.program runtime (fun b => scalarValue (.usize b.toUInt64))
        usizeValue_injective)
      (fun a => sizeRest a.1 a.2) :=
  sizeRest.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalRedArg.sizeRest.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sizeRest.certified.total

/-- `200` if `x` is `1` and `4294967295` otherwise; the body does not use `_b`. -/
def wideRest (_b : Bool) (x : UInt8) : UInt32 := if x == 1 then 200 else 4294967295

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wideRest

/-- Lean source → C correctness for `wideRest`, through a split on `x == 1` in the auxiliary
`wideRest._redArg`, whose returned `4294967295` is the cast of a `long` constant: every execution
of a call of its Clight function on the bytes of `_b` and `x` ends, and it returns
`wideRest _b x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem wideRest.certified.program runtime wideRest.certified.function)
      (clightCallInputs wideRest.certified.program runtime fun a : Bool × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2])
      (clightOutputs wideRest.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => wideRest a.1 a.2) :=
  wideRest.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalRedArg.wideRest.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wideRest.certified.total

end CertiLeanTest.Certify.TotalRedArg
