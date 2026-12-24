import CertiLean.EndToEnd.Closing.Route.CellReplay

/-! # Reads and writes during publication of cached objects -/

namespace CertiLeanTest.Certify.CellCopy

open CertiLean.EndToEnd.CellReplay CertiLean.Runtime CertiLean.Source.Model

-- A push to a published array must return a fresh object.
example : (copyPush (State.empty.allocate ((arrayObject 0 []).withReferences .uncounted)).1
    0 (.tagged 1)).map Prod.snd = some (.heap 1) := by rfl

-- A dangling element cannot be retained by the copy.
example : copyPush (State.empty.allocate ((arrayObject 1 [.heap 1]).withReferences .uncounted)).1
    0 (.tagged 1) = none := by rfl

example : (copyByte (State.empty.allocate ((ByteWriteOp.buffer 0 []).withReferences .uncounted)).1
    0 5).map Prod.snd = some (.heap 1) := by rfl

-- Both index representations read the same value without changing its count.
private def slots := (State.empty.allocate (arrayObject 2 [.tagged 7])).1

example : table ``Array.getInternalBorrowed [.erased, .heap 0, .tagged 0, .erased] slots =
    some (slots, .tagged 7) := by rfl

-- Spare capacity is outside the range of a borrowed read.
example : table ``Array.ugetBorrowed [.erased, .heap 0, .scalar (.usize 1), .erased] slots =
    none := by rfl

-- Self-append needs a live reference to the suffix after releasing the prefix.
example : appendText (State.empty.allocate (.initialString "a")).1 0 0 = none := by rfl

example : (appendText (State.empty.allocate
    ((HeapObject.initialString "λ").withReferences .uncounted)).1 0 0).map Prod.snd =
    some (.heap 1) := by rfl

end CertiLeanTest.Certify.CellCopy
