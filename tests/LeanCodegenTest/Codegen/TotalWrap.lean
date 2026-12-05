/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for `f.codegen.total` over structures with one scalar field, and `Option` results

`certify_codegen` states `f.codegen.total`, level (3) at Clight, for a body whose parameters or
result are structures with one field of a scalar type, not a proof: the structure is the scalar
of its field (`Tactic.Codegen.LeanScalar.wrap`), which is how the compiler represents it, and the
injectivity of its Clight value is that of its field under `congrArg` of the constructor and
structure eta.

* `toI8`, `toI64` (an `Int8` and an `Int64`, the `UInt8` and `UInt64` of their bits),
  `ordDefault` (an `Inhabited Ordering`, its enumeration), `mkW` and `wordOf` (a structure `W`
  with one `UInt32` field, as the result and as the parameter): the call-free total;
* `addI8` (a call of the `lean.h` function `lean_int8_add` on two `Int8`s): the total of the call
  route;
* `mkTagged` (a structure `Tagged` with a `UInt32` field and a proof field): level (1) and no total,
  since `Tagged` is not a scalar (`Float.Model` and `Float32.Model` are such structures).

On the callee route, a function whose result is an `Option` or a product of tagged scalars has the
statement of the module route, read from the final memory, in every generated runtime
`GeneratedRuntime base program dispatcherIds` whose base has no transition for a payload external
function (`GeneratedRuntime.ExcludesOn base`), `EndToEnd.dispatcher` among them
(`Tactic.Codegen.calleeGeneratedTotal?`):

* `someByte` (an `Option UInt8`), `someFlag` (an `Option Bool`, with a branch) and `pairBytes`
  (a `UInt8 × UInt8`): the total;
* `someWord` (an `Option UInt32`, as `EndToEnd.WrapOf.wrap`) and `someChar` (an `Option Char`):
  the total, whose C function calls `lean_box_uint32` to box the field, a payload of the
  generated runtime (`GeneratedRuntime.Payload`) that returns `lean_box(v)` in the same memory;
* `someLong` (an `Option UInt64`): level (1) and no total, since `lean_box_uint64` allocates a
  box and `UInt64` has no encoding of `Tactic.Codegen.resultEncoding?`.
-/

namespace LeanCodegenTest.Codegen.TotalWrap

open LeanCodegen LeanCodegen.Source.Claim LeanCodegen.EndToEnd

/-- The `Int8` of the bits of `x`. -/
def toI8 (x : UInt8) : Int8 := x.toInt8

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toI8

/-- Level 3 at Clight for `toI8`: in every runtime interface, every execution of a call of its
Clight function on the byte `x` with a call continuation ends, and it returns the byte of the bits
of `toI8 x`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem toI8.codegen.program runtime toI8.codegen.function)
      (clightCallInputs toI8.codegen.program runtime fun a : UInt8 =>
        List.map scalarValue [.uint8 a])
      (clightOutputs toI8.codegen.program runtime (fun b : Int8 => scalarValue (.uint8 b.toUInt8))
        fun _ _ h => congrArg Int8.ofUInt8 (uint8Value_injective _ _ h))
      (fun a => toI8 a) :=
  toI8.codegen.total runtime

#check @toI8.codegen.total

/-- The `Int64` of the bits of `x`. -/
def toI64 (x : UInt64) : Int64 := x.toInt64

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen toI64

#check @toI64.codegen.total

set_option warn.classDefReducibility false in
/-- The default `Ordering` `.lt`, as an instance of `Inhabited`. -/
def ordDefault : Inhabited Ordering := ⟨.lt⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen ordDefault

#check @ordDefault.codegen.total

/-- A structure with one `UInt32` field. -/
structure W where
  /-- The field. -/
  v : UInt32

/-- The `W` of `x`. -/
def mkW (x : UInt32) : W := ⟨x⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen mkW

#check @mkW.codegen.total

/-- The field of `w`. -/
def wordOf (w : W) : UInt32 := w.v

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen wordOf

/-- Level 3 at Clight for `wordOf`: in every runtime interface, every execution of a call of its
Clight function on the field of `w` ends, and it returns `w.v`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem wordOf.codegen.program runtime wordOf.codegen.function)
      (clightCallInputs wordOf.codegen.program runtime fun a : W =>
        List.map scalarValue [.uint32 a.v])
      (clightOutputs wordOf.codegen.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => wordOf a) :=
  wordOf.codegen.total runtime

#check @wordOf.codegen.total

/-- The sum of two `Int8`s, by the `lean.h` function `lean_int8_add`. -/
def addI8 (a b : Int8) : Int8 := a + b

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addI8

/-- Level 3 at Clight for `addI8`, by the call route: in every runtime interface, every execution
of a call of its Clight function on the bytes of the bits of `a` and `b` ends, and it returns the
byte of the bits of `a + b`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addI8.codegen.program runtime addI8.codegen.function)
      (clightCallInputs addI8.codegen.program runtime fun a : Int8 × Int8 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint8 a.2.toUInt8])
      (clightOutputs addI8.codegen.program runtime (fun b : Int8 => scalarValue (.uint8 b.toUInt8))
        fun _ _ h => congrArg Int8.ofUInt8 (uint8Value_injective _ _ h))
      (fun a => addI8 a.1 a.2) :=
  addI8.codegen.total runtime

#check @addI8.codegen.total

/-- A structure with a `UInt32` field and a proof field: not a scalar. -/
structure Tagged where
  /-- The field. -/
  v : UInt32
  /-- A proof. -/
  h : True

/-- The `Tagged` of `x`. -/
def mkTagged (x : UInt32) : Tagged := ⟨x, trivial⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen mkTagged

/-- `Tagged` is not a scalar, so `mkTagged` has no total. -/
example : True := by
  run_tac do
    if (← LeanCodegen.Tactic.Codegen.LeanScalar.ofType? (Lean.mkConst ``Tagged)).isSome then
      Lean.throwError "Tagged is a scalar"
  trivial

/-- `some x`. -/
@[noinline] def someByte (x : UInt8) : Option UInt8 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someByte

/-- Level 3 at Clight for `someByte`, by the callee route, in every generated runtime whose base
`base` has no transition for a payload external function: every execution of a call of its Clight
function on the byte `x` ends, and every outcome holds the image of `some x` in its final
memory. -/
example (base : CompCert.V318.Concrete.Runtime.Interface)
    (excludes : CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn base) :
    TotalCorrect
      (clightMemorySystem someByte.codegen.program
        (CompCert.V318.Concrete.Runtime.GeneratedRuntime base someByte.codegen.program
          dispatcherIds) someByte.codegen.function)
      (clightCallInputs someByte.codegen.program
        (CompCert.V318.Concrete.Runtime.GeneratedRuntime base someByte.codegen.program
          dispatcherIds)
        fun a : UInt8 => List.map scalarValue [.uint8 a])
      ((MemRep.image dispatcherIds Encoding.uint8.option).outputs someByte.codegen.program
        (CompCert.V318.Concrete.Runtime.GeneratedRuntime base someByte.codegen.program
          dispatcherIds))
      (fun a => someByte a) :=
  someByte.codegen.total base excludes

/-- The same in the runtime interface `dispatcher`, the generated runtime over the empty
interface (`excludesOn_empty`). -/
example :
    TotalCorrect
      (clightMemorySystem someByte.codegen.program (dispatcher someByte.codegen.program)
        someByte.codegen.function)
      (clightCallInputs someByte.codegen.program (dispatcher someByte.codegen.program)
        fun a : UInt8 => List.map scalarValue [.uint8 a])
      ((MemRep.image dispatcherIds Encoding.uint8.option).outputs someByte.codegen.program
        (dispatcher someByte.codegen.program))
      (fun a => someByte a) :=
  someByte.codegen.total _ excludesOn_empty

#check @someByte.codegen.total

/-- `some b` if `b` holds, `none` otherwise. -/
@[noinline] def someFlag (b : Bool) : Option Bool := if b then some b else none

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someFlag

#check @someFlag.codegen.total

/-- The pair of `x` and `y`. -/
@[noinline] def pairBytes (x y : UInt8) : UInt8 × UInt8 := (x, y)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen pairBytes

/-- Level 3 at Clight for `pairBytes`, by the callee route, in the runtime interface
`dispatcher` (`excludesOn_empty`): every outcome holds the image of `(x, y)` in its final
memory. -/
example :
    TotalCorrect
      (clightMemorySystem pairBytes.codegen.program (dispatcher pairBytes.codegen.program)
        pairBytes.codegen.function)
      (clightCallInputs pairBytes.codegen.program (dispatcher pairBytes.codegen.program)
        fun a : UInt8 × UInt8 => List.map scalarValue [.uint8 a.1, .uint8 a.2])
      ((MemRep.image dispatcherIds (Encoding.uint8.prod Encoding.uint8)).outputs
        pairBytes.codegen.program (dispatcher pairBytes.codegen.program))
      (fun a => pairBytes a.1 a.2) :=
  pairBytes.codegen.total _ excludesOn_empty

#check @pairBytes.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalWrap.toI8.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms toI8.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalWrap.ordDefault.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ordDefault.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalWrap.addI8.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms addI8.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalWrap.someByte.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms someByte.codegen.total

/-- `some x` for a `UInt32`, which `lean_box_uint32` boxes. -/
@[noinline] def someWord (x : UInt32) : Option UInt32 := some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someWord

/-- Level 3 at Clight for `someWord`, by the callee route, in the runtime interface `dispatcher`
(`excludesOn_empty`): every execution of a call of its Clight function on the word `x` ends, and every outcome holds the
image of `some x` in its final memory, a constructor block with tag `1` whose field is
`lean_box(x)`, which `lean_box_uint32` returns. -/
example :
    TotalCorrect
      (clightMemorySystem someWord.codegen.program (dispatcher someWord.codegen.program)
        someWord.codegen.function)
      (clightCallInputs someWord.codegen.program (dispatcher someWord.codegen.program)
        fun a : UInt32 => List.map scalarValue [.uint32 a])
      ((MemRep.image dispatcherIds Encoding.uint32.option).outputs someWord.codegen.program
        (dispatcher someWord.codegen.program))
      (fun a => someWord a) :=
  someWord.codegen.total _ excludesOn_empty

#check @someWord.codegen.total

/--
info: 'LeanCodegenTest.Codegen.TotalWrap.someWord.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms someWord.codegen.total

/-- `some c` for a `Char`, whose code point `lean_box_uint32` boxes. -/
@[noinline] def someChar (c : Char) : Option Char := some c

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someChar

#check @someChar.codegen.total

/-- `some x` for a `UInt64`, which `lean_box_uint64` boxes in a heap block. -/
@[noinline] def someLong (x : UInt64) : Option UInt64 := some x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen someLong

/-- `mkTagged` and `someLong` are certified at level (1), with no `total`. -/
example : True := by
  run_tac do
    for f in [`mkTagged, `someLong] do
      let ns := `LeanCodegenTest.Codegen.TotalWrap ++ f ++ `codegen
      unless (← Lean.getEnv).contains (ns ++ `refines) do
        Lean.throwError "{f} is not certified"
      if (← Lean.getEnv).contains (ns ++ `total) then
        Lean.throwError "{f}.codegen.total was added"
  trivial

end LeanCodegenTest.Codegen.TotalWrap
