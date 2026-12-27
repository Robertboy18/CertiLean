/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.Lemmas

/-!
# Storing back a loaded integer

`State.store_int32_of_load`: when the `int32` load at `block` and `offset` reads the integer
`bits`, an `int32` store of `bits` at the same place that succeeds leaves the memory unchanged.
The load reads `bits` only from four concrete bytes, and the store writes the same four bytes
back. `RefCountRuntimeLayer.IncrementMemory.functional` uses it for an increment that leaves the
count unchanged.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Cells that project to concrete bytes are those bytes. -/
theorem eq_injectBytes_of_projectBytes {cells : List MemValue} {bytes : List UInt8}
    (h : projectBytes cells = some bytes) : cells = injectBytes bytes := by
  induction cells generalizing bytes with
  | nil =>
    simp only [projectBytes, Option.some.injEq] at h
    subst h
    rfl
  | cons cell cells ih =>
    cases cell with
    | byte byte =>
      cases hrest : projectBytes cells with
      | none => simp [projectBytes, hrest] at h
      | some rest =>
        simp only [projectBytes, hrest, Option.map_some, Option.some.injEq] at h
        subst h
        rw [ih hrest]
        rfl
    | undefined => simp [projectBytes] at h
    | fragment => simp [projectBytes] at h

/-- The little-endian number of `bytes` is below `256 ^ bytes.length`. -/
theorem natOfBytes_lt (bytes : List UInt8) : natOfBytes bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [natOfBytes]
  | cons byte bytes ih =>
    have := byte.toNat_lt
    simp only [natOfBytes, List.length_cons, Nat.pow_succ]
    omega

/-- The `bytes.length` little-endian bytes of the number of `bytes` are `bytes`. -/
theorem bytesOfNat_natOfBytes (bytes : List UInt8) :
    bytesOfNat bytes.length (natOfBytes bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
    have := byte.toNat_lt
    simp only [List.length_cons, bytesOfNat, natOfBytes]
    have hmod : (byte.toNat + 256 * natOfBytes bytes) % 256 = byte.toNat := by omega
    have hdiv : (byte.toNat + 256 * natOfBytes bytes) / 256 = natOfBytes bytes := by omega
    rw [hmod, hdiv, ih, UInt8.ofNat_toNat]

/-- Writing back the cells read from `contents` leaves `contents` unchanged. -/
theorem setCells_getCells (contents : Int → MemValue) (offset : Int) (count : Nat) :
    setCells (getCells contents offset count) offset contents = contents := by
  induction count generalizing offset with
  | zero => rfl
  | succ count ih =>
    have hself : updateOffset contents offset (contents offset) = contents := by
      funext query
      simp only [updateOffset]
      split
      · next h => rw [h]
      · rfl
    simp only [getCells, setCells, hself]
    exact ih (offset + 1)

/-- Updating a block with its own contents leaves the map unchanged. -/
theorem updateBlock_self {α : Type} (map : Block → α) (block : Block) :
    updateBlock map block (map block) = map := by
  funext query
  simp only [updateBlock]
  split
  · next h => rw [h]
  · rfl

/-- **Storing back a loaded integer.** When the `int32` load at `block` and `offset` reads
`.int bits`, a successful `int32` store of `.int bits` at the same place returns the memory
unchanged. -/
theorem State.store_int32_of_load {memory stored : State} {block : Block} {offset : Int}
    {bits : UInt32} (loaded : memory.load .int32 block offset = some (.int bits))
    (store : memory.store .int32 block offset (.int bits) = some stored) :
    stored = memory := by
  have hcells : decode .int32 (getCells (memory.contents block) offset 4) = .int bits := by
    simp only [State.load] at loaded
    split at loaded
    · exact Option.some.inj loaded
    · cases loaded
  have hencode : encode .int32 (.int bits) = getCells (memory.contents block) offset 4 := by
    cases hproject : projectBytes (getCells (memory.contents block) offset 4) with
    | none =>
      simp only [decode, hproject] at hcells
      cases hcells
    | some bytes =>
      simp only [decode, hproject, Value.int.injEq] at hcells
      have hcells' := eq_injectBytes_of_projectBytes hproject
      have hlength : bytes.length = 4 := by
        have := congrArg List.length hcells'
        simp only [getCells, List.length_cons, List.length_nil, injectBytes,
          List.length_map] at this
        omega
      have hbits : bits.toNat = natOfBytes bytes := by
        rw [← hcells, UInt32.toNat_ofNat']
        apply Nat.mod_eq_of_lt
        have := natOfBytes_lt bytes
        rw [hlength] at this
        exact this
      simp only [encode]
      rw [hcells', hbits, ← hlength, bytesOfNat_natOfBytes]
  simp only [State.store] at store
  split at store
  · cases store
    rw [hencode, setCells_getCells, updateBlock_self]
  · cases store

end CertiLean.CompCert.V318.Concrete.Memory
