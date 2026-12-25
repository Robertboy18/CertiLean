/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Route.CellReplay
import CertiLean.Tactic.Axioms

/-! # Converting initialized strings and integers -/

namespace CertiLeanTest.Certify.CellConversion

open CertiLean.Runtime CertiLean.Source.Model CertiLean.EndToEnd.CellReplay

#assert_axioms encodeText_sound byteSize_sound unaryCall_sound externalCall_sound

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

end CertiLeanTest.Certify.CellConversion
