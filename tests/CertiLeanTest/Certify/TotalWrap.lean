/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` over structures with one scalar field, and `Option` results

`certilean` states `f.certified.total`, Lean source → C correctness, for a body whose parameters or
result are structures with one scalar data field and possibly proofs: the structure is the scalar
of its field (`Tactic.Certify.LeanScalar.wrap`), which is how the compiler represents it, and the
injectivity of its Clight value is that of its field under `congrArg` of the constructor and
structure eta, or by cases and proof irrelevance.

* `toI8`, `toI64` (an `Int8` and an `Int64`, the `UInt8` and `UInt64` of their bits),
  `ordDefault` (an `Inhabited Ordering`, its enumeration), `mkW` and `wordOf` (a structure `W`
  with one `UInt32` field, as the result and as the parameter): the call-free total;
* `addI8` (a call of the `lean.h` function `lean_int8_add` on two `Int8`s): the total of the call
  route;
* `mkTagged` and `keepBound` exercise construction and transport with erased proofs.

On the callee route, a function whose result is an `Option` or a product of tagged scalars has the
statement of the module route, read from the final memory, in every generated runtime
`GeneratedRuntime base program dispatcherIds` whose base has no transition for a payload external
function (`GeneratedRuntime.ExcludesOn base`), `EndToEnd.dispatcher` among them
(`Tactic.Certify.calleeGeneratedTotal?`):

* `someByte` (an `Option UInt8`), `someFlag` (an `Option Bool`, with a branch) and `pairBytes`
  (a `UInt8 × UInt8`): the total;
* `someWord` (an `Option UInt32`, as `EndToEnd.WrapOf.wrap`) and `someChar` (an `Option Char`):
  the total, whose C function calls `lean_box_uint32` to box the field, a payload of the
  generated runtime (`GeneratedRuntime.Payload`) that returns `lean_box(v)` in the same memory;
* `someLong` (an `Option UInt64`): compiler IR → C refinement and no total, since `lean_box_uint64` allocates a
  box and `UInt64` has no encoding of `Tactic.Certify.resultEncoding?`.
-/

namespace CertiLeanTest.Certify.TotalWrap

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd

/-- The `Int8` of the bits of `x`. -/
def toI8 (x : UInt8) : Int8 := x.toInt8

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toI8

/-- Lean source → C correctness for `toI8`: in every runtime interface, every execution of a call of its
Clight function on the byte `x` with a call continuation ends, and it returns the byte of the bits
of `toI8 x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem toI8.certified.program runtime toI8.certified.function)
      (clightCallInputs toI8.certified.program runtime fun a : UInt8 =>
        List.map scalarValue [.uint8 a])
      (clightOutputs toI8.certified.program runtime (fun b : Int8 => scalarValue (.uint8 b.toUInt8))
        fun _ _ h => congrArg Int8.ofUInt8 (uint8Value_injective _ _ h))
      (fun a => toI8 a) :=
  toI8.certified.total runtime

#check @toI8.certified.total

/-- The `Int64` of the bits of `x`. -/
def toI64 (x : UInt64) : Int64 := x.toInt64

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toI64

#check @toI64.certified.total

set_option warn.classDefReducibility false in
/-- The default `Ordering` `.lt`, as an instance of `Inhabited`. -/
def ordDefault : Inhabited Ordering := ⟨.lt⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordDefault

#check @ordDefault.certified.total

/-- A structure with one `UInt32` field. -/
structure W where
  /-- The field. -/
  v : UInt32

/-- The `W` of `x`. -/
def mkW (x : UInt32) : W := ⟨x⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mkW

#check @mkW.certified.total

/-- The field of `w`. -/
def wordOf (w : W) : UInt32 := w.v

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wordOf

/-- Lean source → C correctness for `wordOf`: in every runtime interface, every execution of a call of its
Clight function on the field of `w` ends, and it returns `w.v`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem wordOf.certified.program runtime wordOf.certified.function)
      (clightCallInputs wordOf.certified.program runtime fun a : W =>
        List.map scalarValue [.uint32 a.v])
      (clightOutputs wordOf.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => wordOf a) :=
  wordOf.certified.total runtime

#check @wordOf.certified.total

/-- The sum of two `Int8`s, by the `lean.h` function `lean_int8_add`. -/
def addI8 (a b : Int8) : Int8 := a + b

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addI8

/-- Lean source → C correctness for `addI8`, by the call route: in every runtime interface, every execution
of a call of its Clight function on the bytes of the bits of `a` and `b` ends, and it returns the
byte of the bits of `a + b`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addI8.certified.program runtime addI8.certified.function)
      (clightCallInputs addI8.certified.program runtime fun a : Int8 × Int8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2.toUInt8])
      (clightOutputs addI8.certified.program runtime (fun b : Int8 => scalarValue (.uint8 b.toUInt8))
        fun _ _ h => congrArg Int8.ofUInt8 (uint8Value_injective _ _ h))
      (fun a => addI8 a.1 a.2) :=
  addI8.certified.total runtime

#check @addI8.certified.total

/-- A structure with a `UInt32` field and an erased proof field. -/
structure Tagged where
  /-- The field. -/
  v : UInt32
  /-- A proof. -/
  h : True

/-- The `Tagged` of `x`. -/
def mkTagged (x : UInt32) : Tagged := ⟨x, trivial⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mkTagged

#check mkTagged.certified.total

/-- Proofs on either side of the data field, including a dependent proof. -/
structure BoundedByte where
  valid : True
  value : UInt8
  bound : value < 128

/-- The C word determines the entire result for every valid input. -/
def keepBound (b : BoundedByte) : BoundedByte := b

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean keepBound

#check keepBound.certified.total

-- Two data fields cannot be encoded by the first field alone.
run_meta do
  let type := Lean.mkApp2 (Lean.mkConst ``Prod [1, 1]) (Lean.mkConst ``UInt32) (Lean.mkConst ``UInt32)
  if (← CertiLean.Tactic.Certify.LeanScalar.ofType? type).isSome then
    throwError "a pair was classified as a scalar"

/-- `some x`. -/
@[noinline] def someByte (x : UInt8) : Option UInt8 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someByte

/-- Lean source → C correctness for `someByte`, by the callee route, in every generated runtime whose base
`base` has no transition for a payload external function: every execution of a call of its Clight
function on the byte `x` ends, and every outcome holds the image of `some x` in its final
memory. -/
example (base : CompCert.V318.Concrete.Runtime.Interface)
    (excludes : CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn base) :
    TotalCorrect
      (clightMemorySystem someByte.certified.program
        (CompCert.V318.Concrete.Runtime.GeneratedRuntime base someByte.certified.program
          dispatcherIds) someByte.certified.function)
      (clightCallInputs someByte.certified.program
        (CompCert.V318.Concrete.Runtime.GeneratedRuntime base someByte.certified.program
          dispatcherIds)
        fun a : UInt8 => List.map scalarValue [.uint8 a])
      ((MemRep.image dispatcherIds Encoding.uint8.option).outputs someByte.certified.program
        (CompCert.V318.Concrete.Runtime.GeneratedRuntime base someByte.certified.program
          dispatcherIds))
      (fun a => someByte a) :=
  someByte.certified.total base excludes

/-- The same in the runtime interface `dispatcher`, the generated runtime over the empty
interface (`excludesOn_empty`). -/
example :
    TotalCorrect
      (clightMemorySystem someByte.certified.program (dispatcher someByte.certified.program)
        someByte.certified.function)
      (clightCallInputs someByte.certified.program (dispatcher someByte.certified.program)
        fun a : UInt8 => List.map scalarValue [.uint8 a])
      ((MemRep.image dispatcherIds Encoding.uint8.option).outputs someByte.certified.program
        (dispatcher someByte.certified.program))
      (fun a => someByte a) :=
  someByte.certified.total _ excludesOn_empty

#check @someByte.certified.total

/-- `some b` if `b` holds, `none` otherwise. -/
@[noinline] def someFlag (b : Bool) : Option Bool := if b then some b else none

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someFlag

#check @someFlag.certified.total

/-- The pair of `x` and `y`. -/
@[noinline] def pairBytes (x y : UInt8) : UInt8 × UInt8 := (x, y)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairBytes

/-- Lean source → C correctness for `pairBytes`, by the callee route, in the runtime interface
`dispatcher` (`excludesOn_empty`): every outcome holds the image of `(x, y)` in its final
memory. -/
example :
    TotalCorrect
      (clightMemorySystem pairBytes.certified.program (dispatcher pairBytes.certified.program)
        pairBytes.certified.function)
      (clightCallInputs pairBytes.certified.program (dispatcher pairBytes.certified.program)
        fun a : UInt8 × UInt8 => List.map scalarValue [.uint8 a.1, .uint8 a.2])
      ((MemRep.image dispatcherIds (Encoding.uint8.prod Encoding.uint8)).outputs
        pairBytes.certified.program (dispatcher pairBytes.certified.program))
      (fun a => pairBytes a.1 a.2) :=
  pairBytes.certified.total _ excludesOn_empty

#check @pairBytes.certified.total

/--
info: 'CertiLeanTest.Certify.TotalWrap.toI8.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms toI8.certified.total

/--
info: 'CertiLeanTest.Certify.TotalWrap.ordDefault.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ordDefault.certified.total

/--
info: 'CertiLeanTest.Certify.TotalWrap.addI8.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms addI8.certified.total

/--
info: 'CertiLeanTest.Certify.TotalWrap.someByte.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms someByte.certified.total

/-- `some x` for a `UInt32`, which `lean_box_uint32` boxes. -/
@[noinline] def someWord (x : UInt32) : Option UInt32 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someWord

/-- Lean source → C correctness for `someWord`, by the callee route, in the runtime interface `dispatcher`
(`excludesOn_empty`): every execution of a call of its Clight function on the word `x` ends, and every outcome holds the
image of `some x` in its final memory, a constructor block with tag `1` whose field is
`lean_box(x)`, which `lean_box_uint32` returns. -/
example :
    TotalCorrect
      (clightMemorySystem someWord.certified.program (dispatcher someWord.certified.program)
        someWord.certified.function)
      (clightCallInputs someWord.certified.program (dispatcher someWord.certified.program)
        fun a : UInt32 => List.map scalarValue [.uint32 a])
      ((MemRep.image dispatcherIds Encoding.uint32.option).outputs someWord.certified.program
        (dispatcher someWord.certified.program))
      (fun a => someWord a) :=
  someWord.certified.total _ excludesOn_empty

#check @someWord.certified.total

/--
info: 'CertiLeanTest.Certify.TotalWrap.someWord.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms someWord.certified.total

/-- `some c` for a `Char`, whose code point `lean_box_uint32` boxes. -/
@[noinline] def someChar (c : Char) : Option Char := some c

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someChar

#check @someChar.certified.total

/-- `some x` for a `UInt64`, which `lean_box_uint64` boxes in a heap block. -/
@[noinline] def someLong (x : UInt64) : Option UInt64 := some x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someLong

/-- `someLong` is certified by compiler IR → C refinement, with no `total`. -/
example : True := by
  run_tac do
    for f in [`someLong] do
      let ns := `CertiLeanTest.Certify.TotalWrap ++ f ++ `certified
      unless (← Lean.getEnv).contains (ns ++ `refines) do
        Lean.throwError "{f} is not certified"
      if (← Lean.getEnv).contains (ns ++ `total) then
        Lean.throwError "{f}.certified.total was added"
  trivial

end CertiLeanTest.Certify.TotalWrap
