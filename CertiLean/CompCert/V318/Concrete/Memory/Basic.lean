/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/Memtype.v, common/Memdata.v, common/Memory.v, common/Values.v, common/Events.v, cfrontend/Clight.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Cop
public import CertiLean.CompCert.V318.Semantics.Model

/-!
# Concrete CompCert 3.18 memory

The executable memory model behind `clightModel`: permissions and chunk layouts
(`Memtype.v`, `Memdata.v`), byte-or-fragment memory cells and their round trips,
blocks with current and maximal permissions (`Memory.v`), `deref_loc` and
`assign_loc`, by-value layout bounds, and the byte offsets of automatic-array
elements.
-/

@[expose] public section

/-!
## Concrete CompCert 3.18 memory permissions

This module mirrors the permission order and memory-chunk layout used by
CompCert 3.18 `common/Memtype.v` and `common/Memdata.v`. The target is the
pinned x86-64 LP64 configuration.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318

/-- The four nonempty CompCert permissions, from strongest to weakest. -/
inductive Permission where
  | freeable
  | writable
  | readable
  | nonempty
  deriving Repr, DecidableEq

/-- CompCert keeps independently observable current and maximal permissions. -/
inductive PermissionKind where
  | maximum
  | current
  deriving Repr

/-- Numeric rank realizing CompCert's `perm_order`. -/
def Permission.rank : Permission → Nat
  | .freeable => 3
  | .writable => 2
  | .readable => 1
  | .nonempty => 0

/-- Whether an actual permission implies a requested permission. -/
def Permission.implies
    (actual requested : Permission) :
    Bool :=
  requested.rank ≤ actual.rank

/-- Every permission implies itself. -/
@[simp]
theorem Permission.implies_refl
    (permission : Permission) :
    permission.implies permission = true := by
  cases permission <;> decide

/-- `freeable` implies every permission. -/
@[simp]
theorem Permission.freeable_implies
    (permission : Permission) :
    Permission.freeable.implies permission = true := by
  cases permission <;> decide

/-- Byte width of a CompCert memory chunk. -/
def chunkSize : Clight.MemoryChunk → Nat
  | .bool
  | .int8Signed
  | .int8Unsigned => 1
  | .int16Signed
  | .int16Unsigned => 2
  | .int32
  | .float32
  | .any32 => 4
  | .int64
  | .float64
  | .any64 => 8

/--
Natural alignment of a CompCert memory chunk: CompCert 3.18 `Memdata.align_chunk`
(common/Memdata.v:88-101) with the x86-64 values `Archi.align_int64 = 8` and
`Archi.align_float64 = 8` (x86_64/Archi.v:27-28). `Mint64` is `align_int64`,
`Mfloat64` is `align_float64` and `Many64` is `Z.max align_int64 align_float64`,
so every 64-bit chunk, LP64 pointers included, requires eight-byte alignment.
-/
def chunkAlignment : Clight.MemoryChunk → Int
  | .bool
  | .int8Signed
  | .int8Unsigned => 1
  | .int16Signed
  | .int16Unsigned => 2
  | .int32
  | .float32
  | .any32 => 4
  | .int64
  | .float64
  | .any64 => 8

/-- On x86-64, CompCert 3.18 aligns every memory chunk at its byte width. -/
theorem chunkAlignment_eq_chunkSize
    (chunk : Clight.MemoryChunk) :
    chunkAlignment chunk = Int.ofNat (chunkSize chunk) := by
  cases chunk <;> rfl

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete CompCert 3.18 memory cells

CompCert memory cells contain either an undefined byte, a concrete byte, or
one fragment of an opaque 32- or 64-bit value. Integer and floating values
are stored as little-endian bytes. LP64 pointers and `Many64` values are
stored as checked eight-cell fragment sequences.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Opaque value widths used by CompCert's fragment encoding. -/
inductive Quantity where
  | q32
  | q64
  deriving Repr, DecidableEq

/-- The byte width of a quantity: 4 for `q32`, 8 for `q64`. -/
def Quantity.size : Quantity → Nat
  | .q32 => 4
  | .q64 => 8

/-- Exact constructors of CompCert 3.18 `Memdata.memval`. -/
inductive MemValue where
  | undefined
  | byte (value : UInt8)
  | fragment (value : Value) (quantity : Quantity) (index : Nat)
  deriving DecidableEq

/-- Little-endian low-byte decomposition. -/
def bytesOfNat : Nat → Nat → List UInt8
  | 0, _ => []
  | count + 1, value =>
      UInt8.ofNat (value % 256) :: bytesOfNat count (value / 256)

/-- Little-endian reconstruction of a byte sequence. -/
def natOfBytes : List UInt8 → Nat
  | [] => 0
  | byte :: bytes =>
      byte.toNat + 256 * natOfBytes bytes

/-- `bytesOfNat count value` has `count` bytes. -/
@[simp]
theorem bytesOfNat_length
    (count value : Nat) :
    (bytesOfNat count value).length = count := by
  induction count generalizing value with
  | zero =>
      rfl
  | succ count inductionHypothesis =>
      simp only [bytesOfNat, List.length_cons,
        inductionHypothesis]

/-- Lift concrete bytes into memory cells. -/
def injectBytes (bytes : List UInt8) : List MemValue :=
  bytes.map .byte

/-- Project a cell sequence only when every cell is a concrete byte. -/
def projectBytes : List MemValue → Option (List UInt8)
  | [] => some []
  | .byte byte :: cells =>
      (projectBytes cells).map (byte :: ·)
  | _ => none

/--
CompCert's descending fragment sequence, whose first index is one less than
the quantity width and whose final index is zero.
-/
def injectValueRec
    (value : Value)
    (quantity : Quantity) :
    Nat → List MemValue
  | 0 => []
  | count + 1 =>
      .fragment value quantity count ::
        injectValueRec value quantity count

/--
The fragment cells of an opaque value: `quantity.size` fragments of `value`, with indices
descending from `quantity.size - 1` to 0.
-/
def injectValue
    (quantity : Quantity)
    (value : Value) :
    List MemValue :=
  injectValueRec value quantity quantity.size

/-- `injectValueRec value quantity count` has `count` cells. -/
@[simp]
theorem injectValueRec_length
    (value : Value)
    (quantity : Quantity)
    (count : Nat) :
    (injectValueRec value quantity count).length = count := by
  induction count with
  | zero =>
      rfl
  | succ count inductionHypothesis =>
      simp only [injectValueRec, List.length_cons,
        inductionHypothesis]

/-- `injectValue quantity value` has `quantity.size` cells. -/
@[simp]
theorem injectValue_length
    (quantity : Quantity)
    (value : Value) :
    (injectValue quantity value).length = quantity.size := by
  simp [injectValue]

/-- Recover an opaque value only from its complete exact fragment sequence. -/
def projectValue
    (quantity : Quantity)
    (cells : List MemValue) :
    Value :=
  match cells with
  | .fragment value _ _ :: _ =>
      if cells = injectValue quantity value then
        value
      else
        .undefined
  | _ => .undefined

/-- A sequence of `count` undefined cells. -/
def undefinedCells (count : Nat) : List MemValue :=
  List.replicate count .undefined

/-- CompCert `Memdata.encode_val` for the pinned 64-bit target. -/
def encode
    (chunk : Clight.MemoryChunk)
    (value : Value) :
    List MemValue :=
  match value, chunk with
  | .int bits, .bool
  | .int bits, .int8Signed
  | .int bits, .int8Unsigned =>
      injectBytes (bytesOfNat 1 bits.toNat)
  | .int bits, .int16Signed
  | .int bits, .int16Unsigned =>
      injectBytes (bytesOfNat 2 bits.toNat)
  | .int bits, .int32 =>
      injectBytes (bytesOfNat 4 bits.toNat)
  | .pointer _ _, .int32 =>
      undefinedCells 4
  | .long bits, .int64 =>
      injectBytes (bytesOfNat 8 bits.toNat)
  | .pointer block offset, .int64 =>
      injectValue .q64 (.pointer block offset)
  | .single bits, .float32 =>
      injectBytes (bytesOfNat 4 bits.toNat)
  | .float bits, .float64 =>
      injectBytes (bytesOfNat 8 bits.toNat)
  | _, .any32 =>
      injectValue .q32 value
  | _, .any64 =>
      injectValue .q64 value
  | _, _ =>
      undefinedCells (chunkSize chunk)

/-- CompCert `Values.load_result` on the pinned 64-bit target. -/
def loadResult
    (chunk : Clight.MemoryChunk)
    (value : Value) :
    Value :=
  match chunk, value with
  | .bool, .int bits =>
      let normalized := Word32.cast .i8 .unsigned bits
      if normalized = Word32.zero ∨ normalized = Word32.one then
        .int normalized
      else
        .undefined
  | .int8Signed, .int bits =>
      .int (Word32.cast .i8 .signed bits)
  | .int8Unsigned, .int bits =>
      .int (Word32.cast .i8 .unsigned bits)
  | .int16Signed, .int bits =>
      .int (Word32.cast .i16 .signed bits)
  | .int16Unsigned, .int bits =>
      .int (Word32.cast .i16 .unsigned bits)
  | .int32, .int bits =>
      .int bits
  | .int64, .long bits =>
      .long bits
  | .int64, .pointer block offset =>
      .pointer block offset
  | .float32, .single bits =>
      .single bits
  | .float64, .float bits =>
      .float bits
  | .any32, .int _
  | .any32, .single _ =>
      value
  | .any64, _ =>
      value
  | _, _ =>
      .undefined

/-- CompCert `Memdata.decode_val`. -/
def decode
    (chunk : Clight.MemoryChunk)
    (cells : List MemValue) :
    Value :=
  match projectBytes cells with
  | some bytes =>
      let natural := natOfBytes bytes
      match chunk with
      | .bool =>
          loadResult .bool (.int (UInt32.ofNat natural))
      | .int8Signed =>
          .int (Word32.cast .i8 .signed (UInt32.ofNat natural))
      | .int8Unsigned =>
          .int (Word32.cast .i8 .unsigned (UInt32.ofNat natural))
      | .int16Signed =>
          .int (Word32.cast .i16 .signed (UInt32.ofNat natural))
      | .int16Unsigned =>
          .int (Word32.cast .i16 .unsigned (UInt32.ofNat natural))
      | .int32 =>
          .int (UInt32.ofNat natural)
      | .int64 =>
          .long (UInt64.ofNat natural)
      | .float32 =>
          .single (UInt32.ofNat natural)
      | .float64 =>
          .float (UInt64.ofNat natural)
      | .any32
      | .any64 =>
          .undefined
  | none =>
      match chunk with
      | .int64
      | .any64 =>
          loadResult chunk (projectValue .q64 cells)
      | .any32 =>
          loadResult chunk (projectValue .q32 cells)
      | _ =>
          .undefined

/-- `encode chunk value` has `chunkSize chunk` cells, for every chunk and value. -/
@[simp]
theorem encode_length
    (chunk : Clight.MemoryChunk)
    (value : Value) :
    (encode chunk value).length = chunkSize chunk := by
  cases value <;> cases chunk <;>
    simp [encode, injectBytes, undefinedCells, chunkSize,
      Quantity.size]

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Round-trip properties of concrete CompCert memory cells

This module proves the representation facts used by typed store/load
readback. Byte encodings reconstruct their little-endian natural number, and
complete fragment sequences reconstruct their opaque value.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Concrete bytes lifted to cells by `injectBytes` project back to the same bytes. -/
@[simp]
theorem projectBytes_injectBytes
    (bytes : List UInt8) :
    projectBytes (injectBytes bytes) = some bytes := by
  induction bytes with
  | nil =>
      rfl
  | cons byte bytes inductionHypothesis =>
      change
        Option.map (fun tail => byte :: tail)
            (projectBytes (injectBytes bytes)) =
          some (byte :: bytes)
      rw [inductionHypothesis]
      rfl

/--
Reconstructing `count` little-endian bytes retains exactly the low
`8 * count` bits.
-/
theorem natOfBytes_bytesOfNat
    (count value : Nat) :
    natOfBytes (bytesOfNat count value) =
      value % 256 ^ count := by
  induction count generalizing value with
  | zero =>
      simpa [bytesOfNat, natOfBytes] using (Nat.mod_one value).symm
  | succ count inductionHypothesis =>
      simp only [bytesOfNat, natOfBytes, inductionHypothesis]
      have byteNat :
          (UInt8.ofNat (value % 256)).toNat = value % 256 :=
        UInt8.toNat_ofNat_of_lt (Nat.mod_lt value (by decide))
      rw [byteNat]
      simpa [Nat.pow_succ, Nat.mul_comm] using
        (Nat.mod_mul
          (a := 256) (b := 256 ^ count) (x := value)).symm

/-- For `value < 256 ^ count`, the `count` little-endian bytes of `value` reconstruct `value`. -/
theorem natOfBytes_bytesOfNat_of_lt
    (count value : Nat)
    (fits : value < 256 ^ count) :
    natOfBytes (bytesOfNat count value) = value := by
  rw [natOfBytes_bytesOfNat]
  exact Nat.mod_eq_of_lt fits

/-- The four little-endian bytes of a `UInt32` reconstruct its value. -/
@[simp]
theorem natOfBytes_bytesOfUInt32
    (value : UInt32) :
    natOfBytes (bytesOfNat 4 value.toNat) = value.toNat := by
  apply natOfBytes_bytesOfNat_of_lt
  exact value.toNat_lt

/-- The eight little-endian bytes of a `UInt64` reconstruct its value. -/
@[simp]
theorem natOfBytes_bytesOfUInt64
    (value : UInt64) :
    natOfBytes (bytesOfNat 8 value.toNat) = value.toNat := by
  apply natOfBytes_bytesOfNat_of_lt
  exact value.toNat_lt

/-- `projectValue` recovers `value` from its fragment sequence `injectValue quantity value`. -/
@[simp]
theorem projectValue_injectValue
    (quantity : Quantity)
    (value : Value) :
    projectValue quantity (injectValue quantity value) = value := by
  cases quantity <;>
    simp [projectValue, injectValue, injectValueRec, Quantity.size]

/--
A fragment sequence holds no concrete bytes: `projectBytes` of `injectValue quantity value` is
`none`.
-/
@[simp]
theorem projectBytes_injectValue
    (quantity : Quantity)
    (value : Value) :
    projectBytes (injectValue quantity value) = none := by
  cases quantity <;>
    simp [projectBytes, injectValue, injectValueRec, Quantity.size]

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete CompCert 3.18 memory state

This module mirrors the executable memory operations from pinned CompCert
3.18 `common/Memory.v`. Blocks contain byte-or-fragment cells and carry both
current and maximal permissions. Allocation uses the current `nextBlock`,
then advances it with `Pos.succ`.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A CompCert-shaped functional memory map. -/
structure State where
  contents : Block → Int → MemValue
  currentPermission : Block → Int → Option Permission
  maximumPermission : Block → Int → Option Permission
  nextBlock : Block

/-- Update a block-indexed map at one block: `block` maps to `value`, every other block as in `map`. -/
def updateBlock
    {α : Type}
    (map : Block → α)
    (block : Block)
    (value : α) :
    Block → α :=
  fun query =>
    if query = block then value else map query

/--
Update an offset-indexed map at one offset: `offset` maps to `value`, every other offset as in
`map`.
-/
def updateOffset
    {α : Type}
    (map : Int → α)
    (offset : Int)
    (value : α) :
    Int → α :=
  fun query =>
    if query = offset then value else map query

/-- Initial CompCert memory, whose first allocatable block is positive one. -/
def empty : State where
  contents := fun _ _ => .undefined
  currentPermission := fun _ _ => none
  maximumPermission := fun _ _ => none
  nextBlock := .one

/-- Whether a block identifier has already been allocated. -/
def State.validBlock
    (memory : State)
    (block : Block) :
    Prop :=
  block.toNat < memory.nextBlock.toNat

/-- Select current or maximal permission at one address. -/
def State.permissionAt
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (offset : Int) :
    Option Permission :=
  match kind with
  | .maximum => memory.maximumPermission block offset
  | .current => memory.currentPermission block offset

/-- Boolean form of CompCert's permission-order query. -/
def State.hasPermission
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (offset : Int)
    (requested : Permission) :
    Bool :=
  match memory.permissionAt kind block offset with
  | some actual => actual.implies requested
  | none => false

/-- Check a predicate at `count` consecutive integer offsets. -/
def allOffsets
    (predicate : Int → Bool) :
    Int → Nat → Bool
  | _, 0 => true
  | offset, count + 1 =>
      predicate offset &&
        allOffsets predicate (offset + 1) count

/--
CompCert's range-permission query. A reversed or empty interval is
vacuously permitted, matching the upstream universal proposition.
-/
def State.rangePermission
    (memory : State)
    (kind : PermissionKind)
    (block : Block)
    (low high : Int)
    (requested : Permission) :
    Bool :=
  allOffsets
    (fun offset =>
      memory.hasPermission kind block offset requested)
    low
    (high - low).toNat

/-- Alignment check used by typed memory accesses. -/
def aligned
    (chunk : Clight.MemoryChunk)
    (offset : Int) :
    Bool :=
  offset % chunkAlignment chunk = 0

/-- Exact `Mem.valid_access` decision procedure. -/
def State.validAccess
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Int)
    (requested : Permission) :
    Bool :=
  memory.rangePermission .current block
      offset (offset + Int.ofNat (chunkSize chunk)) requested &&
    aligned chunk offset

/-- Exact `Mem.valid_pointer`: current nonempty permission at one byte. -/
def State.validPointer
    (memory : State)
    (block : Block)
    (offset : Int) :
    Bool :=
  memory.hasPermission .current block offset .nonempty

/-- Exact one-past-aware pointer validity query. -/
def State.weakValidPointer
    (memory : State)
    (block : Block)
    (offset : Int) :
    Bool :=
  memory.validPointer block offset ||
    memory.validPointer block (offset - 1)

/-- Read consecutive cells from one block. -/
def getCells
    (contents : Int → MemValue) :
    Int → Nat → List MemValue
  | _, 0 => []
  | offset, count + 1 =>
      contents offset ::
        getCells contents (offset + 1) count

/-- Write consecutive cells into one block. -/
def setCells
    (cells : List MemValue)
    (offset : Int)
    (contents : Int → MemValue) :
    Int → MemValue :=
  match cells with
  | [] => contents
  | cell :: tail =>
      setCells tail (offset + 1)
        (updateOffset contents offset cell)

/-- Typed CompCert load. -/
def State.load
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Int) :
    Option Value :=
  if memory.validAccess chunk block offset .readable then
    some
      (decode chunk
        (getCells (memory.contents block) offset
          (chunkSize chunk)))
  else
    none

/-- Read a byte range without imposing typed-access alignment. -/
def State.loadBytes
    (memory : State)
    (block : Block)
    (offset count : Int) :
    Option (List MemValue) :=
  if memory.rangePermission .current block
      offset (offset + count) .readable then
    some
      (getCells (memory.contents block) offset count.toNat)
  else
    none

/-- Typed CompCert store. -/
def State.store
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Int)
    (value : Value) :
    Option State :=
  if memory.validAccess chunk block offset .writable then
    some
      {
        memory with
        contents :=
          updateBlock memory.contents block
            (setCells (encode chunk value) offset
              (memory.contents block))
      }
  else
    none

/--
CompCert 3.18 `Mem.loadv chunk m (Vptr b ofs)` (common/Memory.v:436-443): the
typed load at `Ptrofs.unsigned ofs`, guarded by the explicit check that the
accessed bytes end at or below `Ptrofs.modulus`, which is `2 ^ 64` on LP64.
The check is stated in `Nat`; CompCert states it in `Z`, and the two agree
because both sides are nonnegative.
-/
def State.loadPointer
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Offset) :
    Option Value :=
  if offset.toNat + chunkSize chunk ≤ 2 ^ 64 then
    memory.load chunk block (Int.ofNat offset.toNat)
  else
    none

/--
CompCert 3.18 `Mem.storev chunk m (Vptr b ofs) v` (common/Memory.v:555-562):
the typed store at `Ptrofs.unsigned ofs`, guarded by the same `Ptrofs.modulus`
check as `State.loadPointer`.
-/
def State.storePointer
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Offset)
    (value : Value) :
    Option State :=
  if offset.toNat + chunkSize chunk ≤ 2 ^ 64 then
    memory.store chunk block (Int.ofNat offset.toNat) value
  else
    none

/--
An access whose bytes would extend past `Ptrofs.modulus` (`2 ^ 64`) from an
in-range offset is misaligned: every x86-64 chunk alignment equals the chunk
width, which divides `2 ^ 64`.
-/
theorem aligned_eq_false_of_modulus_lt
    (chunk : Clight.MemoryChunk)
    (offset : Offset)
    (outside : ¬ offset.toNat + chunkSize chunk ≤ 2 ^ 64) :
    aligned chunk (Int.ofNat offset.toNat) = false := by
  have bound : offset.toNat < 18446744073709551616 := offset.toNat_lt
  have past : 18446744073709551616 < offset.toNat + chunkSize chunk := by
    have modulus : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [modulus] at outside
    omega
  unfold aligned
  rw [decide_eq_false_iff_not, chunkAlignment_eq_chunkSize,
    Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  cases chunk <;> simp only [chunkSize] at past ⊢ <;> omega

/--
On x86-64 the CompCert 3.18 `Ptrofs.modulus` check of `Mem.loadv` is implied by
the alignment check of `Mem.load`, so `State.loadPointer` is the typed load.
-/
@[simp]
theorem State.loadPointer_eq
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Offset) :
    memory.loadPointer chunk block offset =
      memory.load chunk block (Int.ofNat offset.toNat) := by
  unfold State.loadPointer
  split
  · rfl
  · rename_i outside
    unfold State.load State.validAccess
    rw [aligned_eq_false_of_modulus_lt chunk offset outside, Bool.and_false]
    rfl

/--
On x86-64 the CompCert 3.18 `Ptrofs.modulus` check of `Mem.storev` is implied by
the alignment check of `Mem.store`, so `State.storePointer` is the typed store.
-/
@[simp]
theorem State.storePointer_eq
    (memory : State)
    (chunk : Clight.MemoryChunk)
    (block : Block)
    (offset : Offset)
    (value : Value) :
    memory.storePointer chunk block offset value =
      memory.store chunk block (Int.ofNat offset.toNat) value := by
  unfold State.storePointer
  split
  · rfl
  · rename_i outside
    unfold State.store State.validAccess
    rw [aligned_eq_false_of_modulus_lt chunk offset outside, Bool.and_false]
    rfl

/-- Store a raw cell sequence without imposing typed-access alignment. -/
def State.storeBytes
    (memory : State)
    (block : Block)
    (offset : Int)
    (cells : List MemValue) :
    Option State :=
  if memory.rangePermission .current block
      offset (offset + Int.ofNat cells.length) .writable then
    some
      {
        memory with
        contents :=
          updateBlock memory.contents block
            (setCells cells offset (memory.contents block))
      }
  else
    none

/--
Allocate a fresh block with freeable permissions on `[low, high)`.
Allocation never fails.
-/
def State.allocate
    (memory : State)
    (low high : Int) :
    State × Block :=
  let block := memory.nextBlock
  let permissions : Int → Option Permission :=
    fun offset =>
      if low ≤ offset ∧ offset < high then
        some .freeable
      else
        none
  ({
      contents :=
        updateBlock memory.contents block
          (fun _ => .undefined)
      currentPermission :=
        updateBlock memory.currentPermission block permissions
      maximumPermission :=
        updateBlock memory.maximumPermission block permissions
      nextBlock :=
        FrontendHelpers.positiveSucc memory.nextBlock
    },
    block)

/--
CompCert 3.18 `extcall_malloc_sem` (`common/Events.v:976-981`) on x86-64,
where `Mptr` is `Mint64` and `size_chunk Mptr = 8`: `Mem.alloc m (-8) size`
followed by the store of the size word `Vptrofs size` at offset `-8`. The
returned pointer is offset 0 of `memory.nextBlock`. `State.malloc_exists`
shows that it is `some` for every `0 ≤ size`.
-/
def State.malloc (memory : State) (size : Int) : Option State :=
  (memory.allocate (-8) size).1.store .int64 memory.nextBlock (-8)
    (.long (Offset.ofInt size))

/-- Remove the permissions of `block` on `[low, high)` from one permission map. -/
def clearRange
    (map : Block → Int → Option Permission)
    (block : Block)
    (low high : Int) :
    Block → Int → Option Permission :=
  fun queryBlock offset =>
    if queryBlock = block ∧ low ≤ offset ∧ offset < high then
      none
    else
      map queryBlock offset

/--
Set both current and maximal permissions over one interval after checking
that every byte currently has freeable permission.

This is CompCert 3.18 `Mem.drop_perm`. Like `free` it leaves the contents unchanged; unlike
`free`, which removes the permissions, it sets them to `permission`.
-/
def State.dropPermission
    (memory : State)
    (block : Block)
    (low high : Int)
    (permission : Permission) :
    Option State :=
  if memory.rangePermission .current block low high .freeable then
    let dropped :=
      fun (map : Block → Int → Option Permission) =>
        fun queryBlock offset =>
          if queryBlock = block ∧ low ≤ offset ∧ offset < high then
            some permission
          else
            map queryBlock offset
    some
      {
        memory with
        currentPermission := dropped memory.currentPermission
        maximumPermission := dropped memory.maximumPermission
      }
  else
    none

/-- Free one interval when every byte currently has freeable permission. -/
def State.free
    (memory : State)
    (block : Block)
    (low high : Int) :
    Option State :=
  if memory.rangePermission .current block low high .freeable then
    some
      {
        memory with
        currentPermission :=
          clearRange memory.currentPermission block low high
        maximumPermission :=
          clearRange memory.maximumPermission block low high
      }
  else
    none

/-- Sequential form of CompCert `Mem.free_list`. -/
def State.freeList :
    State → List (Block × Int × Int) → Option State
  | memory, [] => some memory
  | memory, (block, low, high) :: ranges =>
      match memory.free block low high with
      | none => none
      | some freed => freed.freeList ranges

/--
CompCert 3.18 `extcall_free_sem` (`common/Events.v:1061-1068`) on x86-64 for the pointer
`Vptr block Ptrofs.zero`: `Mem.load Mptr` of the size word `sz` at offset `-8`, then `Mem.free`
from offset `-8` to `Ptrofs.unsigned sz`. It is `none` when the load fails or returns no 64-bit
integer (CompCert has no transition then) and when those bytes are not freeable. The block of
`State.malloc memory size` holds the size word `size` (`State.load_malloc`).
-/
def State.mallocFree (memory : State) (block : Block) : Option State :=
  match memory.load .int64 block (-8) with
  | some (.long size) => memory.free block (-8) (Int.ofNat size.toNat)
  | _ => none

/-- Scalar-operation context induced by one concrete memory state type. -/
def scalarContext
    (composites : CompositeEnvironment) :
    Scalar.Context State where
  composites := composites
  validPointer := fun memory block offset =>
    memory.validPointer block offset

/-- `State.allocate` returns the block `memory.nextBlock`. -/
@[simp]
theorem allocate_block
    (memory : State)
    (low high : Int) :
    (memory.allocate low high).2 = memory.nextBlock := by
  rfl

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete Clight memory access

This module implements CompCert 3.18 `Clight.deref_loc` and `assign_loc` for
the concrete memory state. It covers by-value scalar accesses, array/function
references, aggregate copies, and packed bitfields.
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Unsigned carrier chunk used for one bitfield storage unit. -/
def bitfieldCarrierChunk :
    Clight.IntSize → Clight.MemoryChunk
  | .i8
  | .ibool => .int8Unsigned
  | .i16 => .int16Unsigned
  | .i32 => .int32

/--
The signedness carried by the Clight l-value type for one bitfield.
Narrow fields are represented by a signed integer type.
-/
def bitfieldValueSignedness
    (size : Clight.IntSize)
    (declared : Clight.Signedness)
    (width : Int) :
    Clight.Signedness :=
  if width < bitSizeOfIntSize size then
    .signed
  else
    declared

/--
Whether a bit field at bit `position` with `width` bits fits its carrier of integer size `size`:
`0 ≤ position`, `0 < width ≤ bitSizeOfIntSize size`, and
`position + width ≤ bitAlignmentOfIntSize size`.
-/
def bitfieldRangeValid
    (size : Clight.IntSize)
    (position width : Int) :
    Bool :=
  decide
    (0 ≤ position ∧
      0 < width ∧
      width ≤ bitSizeOfIntSize size ∧
      position + width ≤ bitAlignmentOfIntSize size)

/-- CompCert `Int.unsigned_bitfield_extract` and signed counterpart. -/
def extractBitfield
    (size : Clight.IntSize)
    (signedness : Clight.Signedness)
    (position width : Int)
    (carrier : UInt32) :
    UInt32 :=
  let shifted :=
    FixedWidth.unsignedShiftRight carrier.toBitVec position.toNat
  let extracted :=
    if size = .ibool ∨ signedness = .unsigned then
      FixedWidth.zeroExtend width.toNat shifted
    else
      FixedWidth.signExtend width.toNat shifted
  UInt32.ofBitVec extracted

/-- CompCert `Int.bitfield_insert` on a little-endian 32-bit carrier. -/
def insertBitfield
    (position width : Int)
    (carrier inserted : UInt32) :
    UInt32 :=
  let lowMask : BitVec 32 :=
    BitVec.ofNat 32 (2 ^ width.toNat - 1)
  let mask :=
    FixedWidth.shiftLeft lowMask position.toNat
  let payload :=
    FixedWidth.shiftLeft
      (FixedWidth.zeroExtend width.toNat inserted.toBitVec)
      position.toNat
  UInt32.ofBitVec
    (FixedWidth.bitOr payload
      (FixedWidth.bitAnd carrier.toBitVec
        (FixedWidth.bitNot mask)))

/-- Deterministic implementation of Clight location dereference. -/
def dereferenceLocation
    (type : Clight.CType)
    (memory : State)
    (block : Block)
    (offset : Offset)
    (bitfield : Bitfield) :
    Option Value :=
  match bitfield with
  | .full =>
      match accessMode type with
      | .byValue chunk =>
          memory.loadPointer chunk block offset
      | .byReference
      | .byCopy =>
          some (.pointer block offset)
      | .byNothing =>
          none
  | .bits size signedness position width =>
      match type with
      | .int valueSize valueSignedness _ =>
          if bitfieldRangeValid size position width &&
              decide (valueSize = size) &&
              decide
                (valueSignedness =
                  bitfieldValueSignedness size signedness width) then
            match
                memory.loadPointer (bitfieldCarrierChunk size) block
                  offset with
            | some (.int carrier) =>
                some
                  (.int
                    (extractBitfield size signedness
                      position width carrier))
            | _ => none
          else
            none
      | _ => none

/--
The overlap condition of an aggregate copy of `size` bytes: the source and destination are in
different blocks, start at the same offset, or have disjoint byte ranges.
-/
def sameOrDisjoint
    (destinationBlock sourceBlock : Block)
    (destinationOffset sourceOffset size : Int) :
    Bool :=
  decide
    (sourceBlock ≠ destinationBlock ∨
      sourceOffset = destinationOffset ∨
      sourceOffset + size ≤ destinationOffset ∨
      destinationOffset + size ≤ sourceOffset)

/-- Whether `offset` is a multiple of `alignment`. -/
def copyAligned
    (alignment offset : Int) :
    Bool :=
  offset % alignment = 0

/-- Deterministic implementation of Clight location assignment. -/
def assignLocation
    (composites : CompositeEnvironment)
    (type : Clight.CType)
    (memory : State)
    (block : Block)
    (offset : Offset)
    (bitfield : Bitfield)
    (value : Value) :
    Option State :=
  match bitfield with
  | .full =>
      match accessMode type with
      | .byValue chunk =>
          memory.storePointer chunk block offset value
      | .byCopy =>
          match value with
          | .pointer sourceBlock sourceOffset =>
              let count := sizeOf composites type
              let alignment := alignOfBlockCopy composites type
              let destinationOffset := Int.ofNat offset.toNat
              let sourceOffset := Int.ofNat sourceOffset.toNat
              let alignmentValid :=
                count ≤ 0 ||
                  (copyAligned alignment sourceOffset &&
                    copyAligned alignment destinationOffset)
              if alignmentValid &&
                  sameOrDisjoint block sourceBlock
                    destinationOffset sourceOffset count then
                match
                    memory.loadBytes sourceBlock sourceOffset count with
                | some cells =>
                    memory.storeBytes block destinationOffset cells
                | none => none
              else
                none
          | _ => none
      | .byReference
      | .byNothing =>
          none
  | .bits size signedness position width =>
      match type, value with
      | .int valueSize valueSignedness _, .int inserted =>
          if bitfieldRangeValid size position width &&
              decide (valueSize = size) &&
              decide
                (valueSignedness =
                  bitfieldValueSignedness size signedness width) then
            match
                memory.loadPointer (bitfieldCarrierChunk size) block
                  offset with
            | some (.int carrier) =>
                memory.storePointer (bitfieldCarrierChunk size) block
                  offset
                  (.int
                    (insertBitfield position width carrier inserted))
            | _ => none
          else
            none
      | _, _ => none

/-- Relational form expected by `ClightSemantics.Model.dereference`. -/
def dereference
    (type : Clight.CType)
    (memory : State)
    (block : Block)
    (offset : Offset)
    (bitfield : Bitfield)
    (value : Value) :
    Prop :=
  dereferenceLocation type memory block offset bitfield = some value

/-- Relational form expected by `ClightSemantics.Model.assign`. -/
def assign
    (composites : CompositeEnvironment)
    (type : Clight.CType)
    (memory : State)
    (block : Block)
    (offset : Offset)
    (bitfield : Bitfield)
    (value : Value)
    (assignedMemory : State) :
    Prop :=
  assignLocation composites type memory block offset bitfield value =
    some assignedMemory

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Concrete by-value layout properties

The chunk selected by a by-value Clight type has exactly that type's concrete
LP64 size. The resulting size and alignment bounds are used by local
allocation and automatic-array proofs.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Memory

/-- Every abstract by-value type selects a concrete memory chunk. -/
theorem accessMode_of_byValueType
    {type : Clight.CType}
    (byValue : ClightSemantics.ByValueType type) :
    ∃ chunk, accessMode type = .byValue chunk := by
  cases byValue with
  | int size signedness attributes =>
      cases size <;> cases signedness <;> exact ⟨_, rfl⟩
  | long signedness attributes =>
      exact ⟨.int64, rfl⟩
  | float size attributes =>
      cases size <;> exact ⟨_, rfl⟩
  | pointer pointee attributes =>
      exact ⟨.int64, rfl⟩

/-- A by-value memory chunk has exactly the size of its Clight type. -/
theorem chunkSize_eq_sizeOf_of_accessMode
    (environment : CompositeEnvironment)
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    (accessEquation : accessMode type = .byValue chunk) :
    Int.ofNat (chunkSize chunk) = sizeOf environment type := by
  cases type with
  | void =>
      simp [accessMode] at accessEquation
  | int size signedness attributes =>
      cases size <;> cases signedness <;>
        simp only [accessMode] at accessEquation <;>
        cases accessEquation <;> rfl
  | long signedness attributes =>
      simp only [accessMode] at accessEquation
      cases accessEquation
      rfl
  | float size attributes =>
      cases size <;>
        simp only [accessMode] at accessEquation <;>
        cases accessEquation <;> rfl
  | pointer pointee attributes =>
      simp only [accessMode] at accessEquation
      cases accessEquation
      rfl
  | array element length attributes =>
      simp [accessMode] at accessEquation
  | function arguments result convention =>
      simp [accessMode] at accessEquation
  | struct name attributes =>
      simp [accessMode] at accessEquation
  | union name attributes =>
      simp [accessMode] at accessEquation

/-- Every by-value Clight type occupies a positive number of bytes. -/
theorem sizeOf_positive_of_accessMode
    (environment : CompositeEnvironment)
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    (accessEquation : accessMode type = .byValue chunk) :
    0 < sizeOf environment type := by
  rw [← chunkSize_eq_sizeOf_of_accessMode environment accessEquation]
  cases chunk <;> decide

/-- Every by-value Clight type on the pinned LP64 target occupies at most 8 bytes. -/
theorem sizeOf_le_eight_of_accessMode
    (environment : CompositeEnvironment)
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    (accessEquation : accessMode type = .byValue chunk) :
    sizeOf environment type ≤ 8 := by
  rw [← chunkSize_eq_sizeOf_of_accessMode environment accessEquation]
  cases chunk <;> decide

/--
The selected chunk alignment divides every scaled by-value element offset: the alignment is
the chunk size (`Memory.chunkAlignment_eq_chunkSize`), which is the size of the type.
-/
theorem chunkAlignment_dvd_scaled_size
    (environment : CompositeEnvironment)
    {type : Clight.CType}
    {chunk : Clight.MemoryChunk}
    (accessEquation : accessMode type = .byValue chunk)
    (index : Nat) :
    chunkAlignment chunk ∣
      sizeOf environment type * Int.ofNat index := by
  rw [← chunkSize_eq_sizeOf_of_accessMode environment accessEquation,
    chunkAlignment_eq_chunkSize]
  exact Int.dvd_mul_right _ _

end CertiLean.CompCert.V318.Concrete

/-!
## Concrete automatic-array offsets

Generated signed-`int` array indices produce exact, unwrapped LP64 byte
offsets for every concrete by-value element type.
-/

namespace CertiLean.CompCert.V318.Concrete

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Memory

/--
The concrete pointer offset for an automatic-array element converts back to
the mathematical scaled element offset throughout the generated signed-`int`
index range.
-/
theorem automaticArrayElementOffset_toInt
    (environment : CompositeEnvironment)
    {elementType : Clight.CType}
    {chunk : Clight.MemoryChunk}
    (accessEquation :
      accessMode elementType = .byValue chunk)
    (index : Nat)
    (indexFit : index < 2 ^ 31) :
    Int.ofNat
        (Offset.add Offset.zero
          (Offset.ofInt
            (sizeOf environment elementType *
              Int.ofNat index))).toNat =
      sizeOf environment elementType * Int.ofNat index := by
  rw [Offset.zero_add]
  apply Offset.intOfNat_toNat_ofInt
  · exact
      Int.mul_nonneg
        (Int.le_of_lt
          (sizeOf_positive_of_accessMode environment accessEquation))
        (Int.natCast_nonneg index)
  · have sizeBound :
        sizeOf environment elementType ≤ 8 :=
      sizeOf_le_eight_of_accessMode environment accessEquation
    have indexBound :
        (Int.ofNat index : Int) < 2 ^ 31 := by
      simpa using (Int.ofNat_lt.mpr indexFit)
    calc
      sizeOf environment elementType * Int.ofNat index ≤
          8 * Int.ofNat index :=
        Int.mul_le_mul_of_nonneg_right sizeBound
          (Int.natCast_nonneg index)
      _ < 8 * (2 ^ 31) :=
        Int.mul_lt_mul_of_pos_left indexBound (by decide)
      _ < 2 ^ 64 := by decide

end CertiLean.CompCert.V318.Concrete

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions), the
`else_eq` lemmas below and the `eq_def` lemmas below. -/
attribute [local simp] CertiLean.CompCert.V318.Concrete.Memory.State.allocate
  CertiLean.CompCert.V318.Concrete.Memory.State.freeList
  CertiLean.CompCert.V318.Concrete.Memory.State.freeList.eq_def
  CertiLean.CompCert.V318.Concrete.Memory.State.hasPermission
  CertiLean.CompCert.V318.Concrete.Memory.State.mallocFree._sparseCasesOn_1.else_eq
  CertiLean.CompCert.V318.Concrete.Memory.State.permissionAt
  CertiLean.CompCert.V318.Concrete.Memory.State.rangePermission
  CertiLean.CompCert.V318.Concrete.Memory.State.validAccess CertiLean.CompCert.V318.Concrete.Memory.State.validBlock
  CertiLean.CompCert.V318.Concrete.Memory.aligned CertiLean.CompCert.V318.Concrete.Memory.assign
  CertiLean.CompCert.V318.Concrete.Memory.chunkAlignment CertiLean.CompCert.V318.Concrete.Memory.clearRange
  CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation._sparseCasesOn_5.else_eq
  CertiLean.CompCert.V318.Concrete.Memory.getCells CertiLean.CompCert.V318.Concrete.Memory.getCells.eq_def
  CertiLean.CompCert.V318.Concrete.Memory.loadResult CertiLean.CompCert.V318.Concrete.Memory.scalarContext
  CertiLean.CompCert.V318.Concrete.Memory.setCells CertiLean.CompCert.V318.Concrete.Memory.setCells.eq_def
  CertiLean.CompCert.V318.Concrete.Memory.updateBlock CertiLean.CompCert.V318.Concrete.Memory.updateOffset
