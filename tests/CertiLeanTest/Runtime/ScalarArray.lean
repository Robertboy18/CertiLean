/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.Scalar.Reads
import CertiLean.Source.Claim.ScalarPayload

/-!
# The five scalar read contracts

The second word has a NaN payload. Both C accessors must return those exact
bits. The size is two, as a tagged number and as a word, and both index
representations reject the upper bound.
-/

namespace CertiLeanTest.Runtime.ScalarArray

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Source.Model

/-- Resolution by Lean declaration must give each of the intended external entries. -/
example : contract_rows% [ByteArray.uget, FloatArray.size, FloatArray.get, FloatArray.uget] =
    [byteArrayUgetEntry, floatArrayFgetEntry, floatArraySizeEntry, floatArrayUgetEntry] := rfl

/-- One entry serves the size words of the two formats. -/
example : contract_rows% [ByteArray.usize] = contract_rows% [FloatArray.usize] ∧
    contract_rows% [ByteArray.usize] = [scalarArraySizeEntry] := ⟨rfl, rfl⟩

/-- Call the model on a size word followed by two live elements at offset 24. -/
private def load (kind : ScalarKind) (idx : ScalarIndex) (size : Bool) (args : List Value) :
    Option Nat := do
  let b := Memory.empty.nextBlock
  let allocated ← Memory.empty.malloc 40
  let sized ← allocated.store .int64 b 8 (.long 2)
  let memory ← sized.storeBytes b 24 (Memory.injectBytes (match kind with
    | .byte => [7, 43]
    | .float => ScalarKind.pack [0x8000000000000000, 0x7ff80000000000aa]))
  let read := if size then ScalarArray.size kind idx else ScalarArray.get kind
  match ← ScalarArray.model kind idx read memory (.pointer b Offset.zero :: args) with
  | .int n => return n.toNat
  | .long n | .float n => return n.toNat
  | _ => none

/-- info: some 43 -/
#guard_msgs in
#eval load .byte .word false [.long 1]

/-- info: none -/
#guard_msgs in
#eval load .byte .word false [.long 2]

/-- info: some 5 -/
#guard_msgs in
#eval load .float .boxed true []

/-- info: none -/
#guard_msgs in
#eval load .float .boxed true [.long 0]

/-- info: some 2 -/
#guard_msgs in
#eval load .float .word true []

/-- info: some 2 -/
#guard_msgs in
#eval load .byte .word true []

/-- info: some 9221120237041090730 -/
#guard_msgs in
#eval load .float .boxed false [.long (taggedWord 1)]

/-- info: none -/
#guard_msgs in
#eval load .float .boxed false [.long (taggedWord 2)]

/-- info: some 9221120237041090730 -/
#guard_msgs in
#eval load .float .word false [.long 1]

/-- info: none -/
#guard_msgs in
#eval load .float .word false [.long 2]

end CertiLeanTest.Runtime.ScalarArray
