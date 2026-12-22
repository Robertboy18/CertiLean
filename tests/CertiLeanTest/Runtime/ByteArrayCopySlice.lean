/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.ByteArrayGrow
import CertiLean.EndToEnd.ReplayByteBuffer

/-!
# The registered byte slice contract

The in-place operation overwrites a middle range in place, clips its source, appends beyond the destination
and fails when the initialized prefix would exceed the allocation. An alias of an exclusive
destination is rejected before `memcpy`. A safe self-copy can grow the destination.
-/

namespace CertiLeanTest.Runtime.ByteArrayCopySlice

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EndToEnd.Replay

/-- The attribute resolves the Lean name to the six-argument entry. -/
example : contract_rows% [ByteArray.copySlice] = [byteArrayCopySliceEntry] := rfl

/-- Run the contract's checked memory operation, returning payload bytes and capacity. -/
private def copied (i j n : Nat) (precise alias : Bool) (cap : Nat := 4) :
    Option (List UInt8 × Nat) := do
  let src := Memory.empty.nextBlock
  let before ← ByteBuffer.build Memory.empty 3 [7, 8, 9]
  let dst := before.nextBlock
  let memory ← ByteBuffer.build before cap [1, 2, 3, 4]
  let inputs := ByteSlice.args (if alias then dst else src) i dst j n precise
  let (.pointer b _, out) ← ByteSlice.run memory inputs | none
  let ⟨xs, _⟩ ← ByteBuffer.byteArrayAt out b
  let .long cap ← out.load .int64 b 16 | none
  return (xs, cap.toNat)

/-- info: some ([1, 8, 9, 4], 4) -/
#guard_msgs in
#eval copied 1 1 8 true false

/-- info: some ([1, 2, 3, 4, 7, 8], 6) -/
#guard_msgs in
#eval copied 0 9 2 false false 6

/-- info: none -/
#guard_msgs in
#eval copied 0 9 2 false false

/-- info: some ([1, 2, 3, 4], 4) -/
#guard_msgs in
#eval copied 4 0 2 true false

/-- info: none -/
#guard_msgs in
#eval copied 0 2 2 true true

open CertiLean.Source.Model.ByteWriteOp

/-- Both capacity policies copy the old bytes when a shared destination is also the
source. Only growth distinguishes exact capacity from the doubled minimum. -/
private def shared (precise : Bool) (cap : Nat) : List UInt8 × Nat :=
  let ys := [1, 2, 3, 4]
  let edit := Edit.slice () ys 1 4 2 precise
  (edit.result ys, edit.capacity cap ys)

/-- info: ([1, 2, 3, 4, 2, 3], 6) -/
#guard_msgs in
#eval shared true 4

/-- info: ([1, 2, 3, 4, 2, 3], 12) -/
#guard_msgs in
#eval shared false 4

/-- info: ([1, 2, 3, 4, 2, 3], 9) -/
#guard_msgs in
#eval shared false 9

/-- A self-copy is safe precisely when the other reference stays live. -/
example (b : Block) (xs : List UInt8) (i j n : Nat) (p : Bool) (rc : Int32) :
    (Edit.slice b xs i j n p).Safe b (CertiLean.Runtime.RcModel.decRef rc ≠ none) ↔
      CertiLean.Runtime.RcModel.decRef rc ≠ none := by
  simp [Edit.Safe]

end CertiLeanTest.Runtime.ByteArrayCopySlice
