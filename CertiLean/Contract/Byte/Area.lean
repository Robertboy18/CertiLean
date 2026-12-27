/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArraySpace
public import CertiLean.Contract.PayloadPart

/-! # Byte storage across reference count changes

The capacity and width are needed even when copying a persistent destination.
Only a counted block needs malloc metadata and write and free permissions. Keep both properties
independent of the count word so the usual payload frame laws apply.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim (arrayDataOffset)
open Contract.ByteWrite (Buffer header)

/-- The part of a width-one array that does not change when it becomes persistent. -/
structure ByteSpace (m : Memory.State) (b : Block) (c : Nat) : Prop where
  tag : ∃ bytes, m.load .int32 b 4 = some (.int (header bytes))
  capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat c))
  fits : arrayDataOffset + c < UInt64.size

/-- The allocation evidence used for a write or a last release. -/
structure ByteOwner (m : Memory.State) (b : Block) (c : Nat) : Prop where
  allocation : m.load .int64 b (-8) =
    some (.long (Offset.ofInt (Int.ofNat (arrayDataOffset + c))))
  free : m.rangePermission .current b (-8) (Int.ofNat (arrayDataOffset + c)) .freeable = true
  write : m.rangePermission .current b 0 (Int.ofNat (arrayDataOffset + c)) .writable = true

/-- Select the capacity from the logical byte array, leaving all other payloads unrestricted. -/
def BytePart (part : Memory.State → Block → Nat → Prop) (payload : CertiLean.Runtime.Payload)
    (m : Memory.State) (b : Block) : Prop :=
  ∀ n c xs, payload = .scalarArray 1 n c xs → part m b c

/-- Neither the capacity nor the packed width and tag overlap the count word. -/
theorem byteSpace_reads : PayloadReads (BytePart ByteSpace) where
  agrees := by
    intro _ _ _ _ held same n c xs eq
    obtain ⟨⟨k, tag⟩, cap, fits⟩ := held n c xs eq
    exact ⟨⟨k, (same.load _ _).symm.trans tag⟩, (same.load _ _).symm.trans cap, fits⟩
  count := by
    intro _ _ _ _ _ held store n c xs eq
    obtain ⟨⟨k, tag⟩, cap, fits⟩ := held n c xs eq
    exact ⟨⟨k, (Memory.State.load_store_other_same_block store (by decide)).trans tag⟩,
      (Memory.State.load_store_other_same_block store (by decide)).trans cap, fits⟩
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

/-- Storing a count preserves the allocation prefix and all permissions. -/
theorem byteOwner_reads : PayloadReads (BytePart ByteOwner) where
  agrees := by
    intro _ _ _ _ held same n c xs eq
    obtain ⟨size, free, write⟩ := held n c xs eq
    exact ⟨(same.load _ _).symm.trans size, (same.rangePermission ..).symm.trans free,
      (same.rangePermission ..).symm.trans write⟩
  count := by
    intro _ _ _ _ _ held store n c xs eq
    obtain ⟨size, free, write⟩ := held n c xs eq
    refine ⟨?_, ?_, ?_⟩
    · rw [Memory.State.load_store_other_same_block store (by decide)]; exact size
    · rw [Memory.State.rangePermission_store store]; exact free
    · rw [Memory.State.rangePermission_store store]; exact write
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

end CertiLean.CompCert.V318.Concrete.Runtime
