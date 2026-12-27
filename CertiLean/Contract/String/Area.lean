/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.PayloadPart
public import CertiLean.Simulation.Claim.Fresh

/-! # Space available in counted string objects

A string read only uses a lower bound on the capacity. A write also needs to know
whether the existing block has room. Keep the actual capacity and write permissions
through changes of reference count.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A counted string occupies a writable block with its source capacity. -/
structure StringArea (m : Memory.State) (b : Block) (cap : Nat) : Prop where
  fits : 32 + cap < UInt64.size
  header : m.load .int32 b 4 = some (.int stringHeaderWord)
  capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat cap))
  writable : m.rangePermission .current b (-8) (32 + (cap : Int)) .writable = true

/-- An ASCII update copies the old capacity even on a persistent string. -/
def StringCaps (payload : CertiLean.Runtime.Payload) (m : Memory.State) (b : Block) : Prop :=
  ∀ size cap length bytes, payload = .string size cap length bytes →
    m.load .int64 b 16 = some (.long (UInt64.ofNat cap))

theorem stringCaps_reads : PayloadReads StringCaps where
  agrees := fun _ _ _ _ held agreement _ _ _ _ eq =>
    (agreement.load _ _).symm.trans (held _ _ _ _ eq)
  count := fun _ _ _ _ _ held stored _ _ _ _ eq =>
    (Memory.State.load_store_other_same_block stored (by decide)).trans (held _ _ _ _ eq)
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

def StringAreas (payload : CertiLean.Runtime.Payload) (m : Memory.State) (b : Block) : Prop :=
  ∀ size cap length bytes, payload = .string size cap length bytes → StringArea m b cap

theorem stringAreas_reads : PayloadReads StringAreas where
  agrees := fun _ _ _ _ held agreement _ _ _ _ eq =>
    let area := held _ _ _ _ eq
    ⟨area.fits, (agreement.load _ _).symm.trans area.header,
      (agreement.load _ _).symm.trans area.capacity, (agreement.rangePermission ..).symm.trans area.writable⟩
  count := fun _ _ _ _ _ held stored _ _ _ _ eq => by
    have area := held _ _ _ _ eq
    refine ⟨area.fits, ?_, ?_, ?_⟩
    · rw [Memory.State.load_store_other_same_block stored (by decide)]; exact area.header
    · rw [Memory.State.load_store_other_same_block stored (by decide)]; exact area.capacity
    · rw [Memory.State.rangePermission_store stored]; exact area.writable
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

/-- A string made by lean_mk_string_unchecked has room for exactly its bytes and the NUL. -/
theorem StringArea.initial {memory later : Memory.State} {text : String} {source : Block}
    {offset : Int} {count length : Nat}
    (made : stringAllocationMemory memory source offset count length = some later)
    (holds : CertiLean.Source.Claim.stringRep.holds later text (.pointer memory.nextBlock Offset.zero)) :
    StringArea later memory.nextBlock (text.utf8ByteSize + 1) := by
  obtain ⟨_, eq, small, header, size, _⟩ := id holds
  cases eq
  obtain ⟨_, _, sized, cap, _⟩ := stringAllocationMemory_headerReads made
  obtain ⟨fits, _, _, _, _, _, _, _, _, ma, rc, hd, sz, cp, len, _, store, zero⟩ :=
    stringAllocationMemory_stores made
  have same : count = text.utf8ByteSize := by
    have e := congrArg UInt64.toNat (Value.long.inj (Option.some.inj (sized.symm.trans size)))
    unfold stringDataOffset at fits small
    rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)] at e
    omega
  subst count
  refine ⟨fits, header, cap, ?_⟩
  rw [Memory.State.rangePermission_store zero, Memory.State.rangePermission_storeBytes store,
    Memory.State.rangePermission_store len, Memory.State.rangePermission_store cp,
    Memory.State.rangePermission_store sz, Memory.State.rangePermission_store hd,
    Memory.State.rangePermission_store rc, Memory.State.rangePermission_store ma,
    show 32 + ((text.utf8ByteSize + 1 : Nat) : Int) = stringAllocationBytes text.utf8ByteSize by
      simp [stringAllocationBytes, stringDataOffset]]
  exact memory.allocate_rangePermission (-8) _ .writable

end CertiLean.CompCert.V318.Concrete.Runtime
