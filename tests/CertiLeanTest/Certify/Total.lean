/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanExamples.Examples.Cases

/-!
# Tests for `f.certified.total`

`certilean` states `f.certified.total`, Lean source → C correctness (`Source.Claim.TotalCorrect` over
`Source.Claim.clightSystem`), for the certified scalar bodies whose Clight body is call-free and
whose Lean types are scalar types (`Tactic.Certify.totalTheorem?`):

* `pickByte : Bool → UInt8 → UInt8 → UInt8` (a `cases` block on a `Bool` parameter, a `UInt8`
  result) and `isWarm : Shade → Bool` (a `cases` block on an enumeration parameter, a `Bool`
  result): their `total` theorems, at the statements below, with `#print axioms`;
* `choose` of `CertiLeanExamples.Examples.Cases`: `choose.certified.total` has the statement of the hand
  proof `CertiLeanTest.Readback.choose_totalCorrect`;
* `nextShade : Shade → Shade` (an enumeration result): its `total` theorem, whose injectivity
  is `enumValue_injective` with the left inverse `Tactic.Certify.enumBack` of the bytes;
* `Shade.ctorIdx : Shade → Nat` (a `Nat` result): its `total` theorem (the tests of `Nat`
  results are in `CertiLeanTest.Certify.TotalNat`);
* two functions of the random corpus whose `total` the kernel does not prove by `Eq.refl`
  (`casesRefl`), stated with the readback equation rewritten by `readbackLemmas`
  (`normalizedLeaf`): `RandomSeed9.sample08 : Bool → UInt64 → USize`
  (the constant `1`: the `long` word of a `USize` literal depends on the opaque
  `System.Platform.numBits` until `USize.toUInt64_ofNat` rewrites it) and
  `RandomSeed10.sample48 : UInt8 → UInt32 → UInt16` (`if x0 == 1 then 200 + 0 else 200`, which
  the compiler simplifies to `200`: `UInt16.add_zero` and `ite_self`).
-/

namespace CertiLeanTest.Certify.Total

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-- The first of two bytes if `b` holds, the second otherwise. -/
def pickByte (b : Bool) (x y : UInt8) : UInt8 := if b then x else y

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickByte

/-- Lean source → C correctness for `pickByte`: in every runtime interface, every execution of a call of
its Clight function on the bytes of `b`, `x` and `y` with a call continuation ends, and it
returns the byte of `pickByte b x y`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem pickByte.certified.program runtime pickByte.certified.function)
      (clightCallInputs pickByte.certified.program runtime fun a : Bool × UInt8 × UInt8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2.1, .uint8 a.2.2])
      (clightOutputs pickByte.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => pickByte a.1 a.2.1 a.2.2) :=
  pickByte.certified.total runtime

/-- Three shades, which Lean represents by their constructor indices as `UInt8`. -/
inductive Shade where
  | red
  | green
  | blue

/-- Whether a shade is warm. -/
def isWarm : Shade → Bool
  | .red => true
  | .green => false
  | .blue => false

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isWarm

/-- Lean source → C correctness for `isWarm`: every execution of a call of its Clight function on the byte
of the constructor index of `s` ends, and it returns the byte of `isWarm s`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem isWarm.certified.program runtime isWarm.certified.function)
      (clightCallInputs isWarm.certified.program runtime fun s : Shade =>
        List.map scalarValue [.uint8 s.ctorIdx.toUInt8])
      (clightOutputs isWarm.certified.program runtime (fun b => scalarValue (.uint8 b.toUInt8))
        boolValue_injective)
      isWarm :=
  isWarm.certified.total runtime

/-- `choose.certified.total` has the statement of the total correctness theorem
`CertiLeanTest.Readback.choose_totalCorrect`, proved there by hand. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem Examples.choose.certified.program runtime
        Examples.choose.certified.function)
      (clightCallInputs Examples.choose.certified.program runtime fun a : Bool × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2.1, .uint32 a.2.2])
      (clightOutputs Examples.choose.certified.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => Examples.choose a.1 a.2.1 a.2.2) :=
  Examples.choose.certified.total runtime

/-- The next shade. -/
def nextShade : Shade → Shade
  | .red => .green
  | .green => .blue
  | .blue => .red

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nextShade

/-- Lean source → C correctness for `nextShade`: every execution of a call of its Clight function on the
byte of the constructor index of `s` ends, and it returns the byte of the constructor index of
`nextShade s`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem nextShade.certified.program runtime nextShade.certified.function)
      (clightCallInputs nextShade.certified.program runtime fun s : Shade =>
        List.map scalarValue [.uint8 s.ctorIdx.toUInt8])
      (clightOutputs nextShade.certified.program runtime
        (fun s => scalarValue (.uint8 s.ctorIdx.toUInt8))
        (enumValue_injective Shade.ctorIdx
          (fun u => if u = 0 then .red else if u = 1 then .green else .blue)
          fun a => by cases a <;> rfl))
      nextShade :=
  nextShade.certified.total runtime

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Shade.ctorIdx

/-- A `Nat` result has a `total`. -/
example : True := by
  run_tac do
    unless (← Lean.getEnv).contains `CertiLeanTest.Certify.Total.Shade.ctorIdx.certified.total do
      Lean.throwError "Shade.ctorIdx.certified.total is missing"
  trivial

/--
info: 'CertiLeanTest.Certify.Total.pickByte.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pickByte.certified.total

/--
info: 'CertiLeanTest.Certify.Total.isWarm.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isWarm.certified.total

/--
info: 'CertiLeanTest.Certify.Total.nextShade.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nextShade.certified.total

set_option linter.unusedVariables false in
/-- `CertiLeanTest.Corpus.RandomSeed9.sample08`: a `USize` constant. -/
def sample08 (x0 : Bool) (x1 : UInt64) : USize :=
  1

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sample08

/-- Lean source → C correctness for `sample08`: every execution of a call of its Clight function on the
byte of `x0` and the `long` word of `x1` ends, and it returns the `long` word of
`sample08 x0 x1`, the `USize` value `1`, on both platforms of `System.Platform.numBits`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem sample08.certified.program runtime sample08.certified.function)
      (clightCallInputs sample08.certified.program runtime fun a : Bool × UInt64 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint64 a.2])
      (clightOutputs sample08.certified.program runtime (fun b => scalarValue (.usize b.toUInt64))
        usizeValue_injective)
      (fun a => sample08 a.1 a.2) :=
  sample08.certified.total runtime

set_option linter.unusedVariables false in
/-- `CertiLeanTest.Corpus.RandomSeed10.sample48`: a body the compiler simplifies to `200`. -/
def sample48 (x0 : UInt8) (x1 : UInt32) : UInt16 :=
  (if x0 == 1 then (200 + 0) else 200)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sample48

/-- Lean source → C correctness for `sample48`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem sample48.certified.program runtime sample48.certified.function)
      (clightCallInputs sample48.certified.program runtime fun a : UInt8 × UInt32 =>
        List.map scalarValue [.uint8 a.1, .uint32 a.2])
      (clightOutputs sample48.certified.program runtime (fun b => scalarValue (.uint16 b))
        uint16Value_injective)
      (fun a => sample48 a.1 a.2) :=
  sample48.certified.total runtime

example : Refines sample48.certified.program sample48.certified.function
    sample48.certified.params sample48.certified.code Fragment.straightLine.Contract := sample48.certified.refines

example (x0 : UInt8) (x1 : UInt32) : Returns sample48.certified.program sample48.certified.function
    [.uint8 x0, .uint32 x1] (.uint16 200) := sample48.certified.returns x0 x1

example (a : UInt8 × UInt32) : Returns sample48.certified.program sample48.certified.function
    [.uint8 a.1, .uint32 a.2] (.uint16 (sample48 a.1 a.2)) := sample48.certified.returnsValue a

example (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : UInt8 × UInt32) :
    Runtime.Header.Inline.Computes sample48.certified.program runtime sample48.certified.function
      (List.map scalarValue [.uint8 a.1, .uint32 a.2])
      (scalarValue (.uint16 (sample48 a.1 a.2))) := sample48.certified.computes runtime a

/--
info: 'CertiLeanTest.Certify.Total.sample08.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sample08.certified.total

/--
info: 'CertiLeanTest.Certify.Total.sample48.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sample48.certified.total

end CertiLeanTest.Certify.Total
