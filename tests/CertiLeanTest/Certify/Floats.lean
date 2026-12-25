/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean
import CertiLeanTest.Certify.EarlierDecision

/-!
# Tests for certify on functions with floats

Compiler IR → C refinement, for every bit pattern of every float, of ordinary functions with `Float` and `Float32`
parameters, results and fields:

* calls of the functions of `lean.h` (`Source.rowTable`): the arithmetic (`addF`, `addS`, `axpy`),
  the comparisons (`maxF`, `isPos`), a cast (`toU`), a conversion from an integer (`conv`), all
  through a structure with unboxed fields (`norm1`), and such a structure as the result (`swapP`);
* calls of the exported functions of the runtime library (`Source.Model.ScalarOp`), of each of them
  at both formats, and with a function of `lean.h` in the same body (`orElse`).

`sumPair` reads two boxed floats through the counted heap unboxes. `sinPlus` calls the C math
library. A result of `sin` can be any NaN, and no contract of it is stated.
-/

namespace CertiLeanTest.Certify.Floats

/-! ## Functions of `lean.h` -/

def addF (a b : Float) : Float := a + b

def addS (a b : Float32) : Float32 := a + b

def axpy (a x y : Float) : Float := a * x + y

def maxF (a b : Float) : Float := if a < b then b else a

def isPos (a : Float) : Bool := 0.0 < a

def toU (a b : Float) : UInt8 := (a + b).toUInt8

def conv (n : UInt8) : Float := n.toFloat + n.toFloat

/-- A structure whose two fields are unboxed `double`s. -/
structure Point where
  x : Float
  y : Float

def norm1 (p : Point) : Float := p.x + p.y

def swapP (p : Point) : Point := ⟨p.y, p.x⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addF

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addS

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean axpy

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean maxF

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isPos

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toU

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean conv

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean norm1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean swapP

/-! ## Exported functions of the runtime library -/

def bits (x : Float) : UInt64 := x.toBits

def bits32 (x : Float32) : UInt32 := x.toBits

/-- The sign bit flipped, on the bits. -/
def flip (x : Float) : Float := Float.ofBits (x.toBits ^^^ 0x8000000000000000)

def flip32 (x : Float32) : Float32 := Float32.ofBits (x.toBits ^^^ 0x80000000)

def nan (x : Float) : Bool := x.isNaN

def nan32 (x : Float32) : Bool := x.isNaN

def number (x : Float) : Bool := x.isFinite || x.isInf

def number32 (x : Float32) : Bool := x.isFinite || x.isInf

/-- A test and a sum in one body. -/
def orElse (x y : Float) : Float := if x.isNaN then y else x + y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bits

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bits32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flip

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flip32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nan

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nan32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean number

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean number32

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean orElse

/-! ## Heap unboxing and the limit on external math calls -/

/-- The two fields are boxed `double`s. -/
def sumPair (p : Float × Float) : Float := p.1 + p.2

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.Floats.sumPair (witness hole): let fst.2 := proj[0] p.1 -/
#guard_msgs (substring := true, drop warning, error) in
certilean_before_passes sumPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sumPair

def sinPlus (x : Float) : Float := x.sin + 1.0

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.Floats.sinPlus (witness hole, without node checks): let _x.6 := Float.sin x.5 -/
#guard_msgs (substring := true, drop warning, error) in
certilean sinPlus

end CertiLeanTest.Certify.Floats
