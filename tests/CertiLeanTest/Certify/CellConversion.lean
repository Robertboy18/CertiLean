/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.CellReplay
import CertiLean.Tactic.Axioms

/-! # Converting initialized strings and integers -/

namespace CertiLeanTest.Certify.CellConversion

open CertiLean.Runtime CertiLean.Source.Model CertiLean.EndToEnd.CellReplay

#assert_axioms encodeText_sound byteSize_sound hashText_sound unaryCall_sound externalCall_sound
  takesNumber_sound table_sound

-- The copy contains both bytes of the character but no terminating zero.
private def text := HeapObject.initialString "λ"

example : (externalCall ``String.toByteArray [.heap 0] (State.empty.allocate text).1).map
    (fun (s, v) => (s.heap 0, s.heap 1, v)) =
    some (none, some (byteArrayObject [206, 187]), .heap 1) := by rfl

-- A published initializer must survive the release of the input reference.
example : (externalCall ``String.toByteArray [.heap 0]
    (State.empty.allocate (text.withReferences .uncounted)).1).bind (fun (s, _) => s.heap 0) =
    some (text.withReferences .uncounted) := by rfl

example : externalCall ``String.toByteArray [.heap 0] State.empty = none := by rfl

-- The hash borrows its string, so the state after the call is the one before it.
example : externalCall ``String.hash [.heap 0] (State.empty.allocate text).1 =
    some ((State.empty.allocate text).1,
      .scalar (.uint64 (CertiLean.EmitC.ToClight.stringHash "λ"))) := by rfl

example : externalCall ``String.hash [.heap 0] State.empty = none := by rfl

-- The bytes of an array are no string, even when they are valid UTF-8.
example : externalCall ``String.hash [.heap 0]
    (State.empty.allocate (byteArrayObject [206, 187])).1 = none := by rfl

example : externalCall ``Int.trailingZeros [.tagged 24] State.empty =
    some (State.empty, .tagged 3) := by rfl

example : externalCall ``Nat.trailingZeros [.tagged 24] State.empty =
    some (State.empty, .tagged 3) := by rfl

example : externalCall ``Int.trailingZeros [.heap 0] (State.empty.allocate text).1 = none := by rfl

-- The answer counts bytes, with neither the unused capacity nor a final NUL.
example : (externalCall ``ByteArray.size [.heap 0]
    (State.empty.allocate (ByteWriteOp.buffer 8 [206, 187])).1).map Prod.snd =
    some (.tagged 2) := by rfl

example : externalCall ``ByteArray.size [.heap 0] (State.empty.allocate text).1 = none := by rfl

-- A conversion to a word takes every number that fits in the word on every platform.
example (s : State) :
    table ``UInt8.ofNatLT [.tagged 255, .tagged 0] s = some (s, .scalar (.uint8 255)) := by rfl

example (s : State) :
    table ``UInt64.ofNatLT [.tagged 4294967296, .tagged 0] s =
      some (s, .scalar (.uint64 4294967296)) := by rfl

example (s : State) :
    table ``USize.ofNat32 [.tagged 4294967295, .tagged 0] s =
      some (s, .scalar (.usize 4294967295)) := by rfl

example (s : State) :
    table ``Char.ofNatAux [.tagged 955, .tagged 0] s = some (s, .scalar (.uint32 955)) := by rfl

-- It takes no other number: 256 as a byte, a `USize` above 32 bits, and the code of a surrogate.
example (s : State) : table ``UInt8.ofNatLT [.tagged 256, .tagged 0] s = none := by rfl

example (s : State) : table ``USize.ofNatLT [.tagged 4294967296, .tagged 0] s = none := by rfl

example (s : State) : table ``Char.ofNatAux [.tagged 0xd800, .tagged 0] s = none := by rfl

end CertiLeanTest.Certify.CellConversion
