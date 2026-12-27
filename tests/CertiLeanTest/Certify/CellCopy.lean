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

/-! ## Copying byte slices -/

/-- A borrowed source and a destination with room for one more byte. -/
private def buffers : State :=
  ((State.empty.allocate (ByteWriteOp.buffer 3 [1, 2, 3])).1.allocate
    (ByteWriteOp.buffer 3 [7, 8])).1

/-- Observe the returned address, capacity and bytes through the primitive dispatcher. -/
private def copied (s : State) (i dst j n : Nat) (flag : UInt8) :
    Option (Address × Nat × List UInt8) := do
  let (t, .heap a) ← primitiveAt true (fun _ => none) ``ByteArray.copySlice
    [.heap 0, .tagged i, .heap dst, .tagged j, .tagged n, .scalar (.uint8 flag)] s | none
  let o ← t.heap a
  let .scalarArray 1 _ c bytes := o.payload | none
  return (a, c, bytes)

-- A skipped copy and a write with room keep the destination address.
example : copied buffers 4 1 0 1 1 = some (1, 3, [7, 8]) := by rfl
example : copied buffers 1 1 1 2 1 = some (1, 3, [7, 2, 3]) := by rfl

-- Growth consumes the old reference and observes the requested capacity policy.
example : copied buffers 0 1 2 3 1 = some (2, 5, [7, 8, 1, 2, 3]) := by rfl
example : copied buffers 0 1 2 3 0 = some (2, 10, [7, 8, 1, 2, 3]) := by rfl

-- The borrow can alias a published buffer, but cannot outlive its only owner.
example : copied (State.empty.allocate
    ((ByteWriteOp.buffer 2 [3, 4]).withReferences .uncounted)).1 1 0 0 1 1 =
    some (1, 2, [4, 4]) := by rfl
example : copied buffers 0 0 2 2 1 = none := by rfl
example : copied buffers 1 0 0 1 1 = none := by rfl

-- A byte outside the Boolean range or a missing destination is rejected.
example : copied buffers 1 1 0 1 2 = none := by rfl
example : copied buffers 1 9 0 1 1 = none := by rfl

end CertiLeanTest.Certify.CellCopy

/-! # Scalar exports and boxed values during initializer replay -/

namespace CertiLeanTest.Certify.CellScalar

open CertiLean.EndToEnd.CellReplay CertiLean.Runtime Lean.Compiler.LCNF

-- The row accepts a 64-bit argument and returns a scalar in the same state.
example (s : State) :
    externalCall ``Float.ofBits [.scalar (.uint64 0x3ff0000000000000)] s =
      some (s, .scalar (.floatBits 0x3ff0000000000000)) := by rfl

example (s : State) :
    externalCall ``Float32.ofBits [.scalar (.uint64 0)] s = none := by rfl

-- Two hashes of one width have a mix. Words of different widths have none.
example (s : State) (a b : UInt64) :
    externalCall ``mixHash [.scalar (.uint64 a), .scalar (.uint64 b)] s =
      some (s, .scalar (.uint64 (CertiLean.EmitC.ToClight.mixHash64 a b))) := by rfl

example (s : State) (a b : UInt32) :
    externalCall ``mixHash32 [.scalar (.uint32 a), .scalar (.uint32 b)] s =
      some (s, .scalar (.uint32 (CertiLean.EmitC.ToClight.mixHash32 a b))) := by rfl

example (s : State) (a : UInt64) (b : UInt32) :
    externalCall ``mixHash [.scalar (.uint64 a), .scalar (.uint32 b)] s = none := by rfl

example (s : State) (a b : UInt64) :
    externalCall ``mixHash32 [.scalar (.uint64 a), .scalar (.uint64 b)] s = none := by rfl

example (s : State) :
    box ImpureType.float32 (.scalar (.float32Bits 1)) s =
      some (s.allocate (.initialBoxedScalar .little (.float32Bits 1))) := by rfl

example (s : State) :
    box ImpureType.float (.scalar (.float32Bits 1)) s = none := by rfl

end CertiLeanTest.Certify.CellScalar
