/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ByteHash.Body

/-!
# Readable aligned bytes and the fixed-size copy

The first byte position must be a legal C pointer, also for an empty
buffer. Every later position through the end is valid or one past a
valid byte. The fixed-size copy in runtime/hash.cpp:26–28 reads exactly
eight bytes. At an aligned position we derive that load from the eight
individual byte reads, without requiring an additional word load from
the caller.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (bytePointer)

/-- The LP64 buffer representation needed by the hash function. -/
structure Region (m : Memory.State) (block : Block) (base : Nat) (xs : List UInt8) : Prop where
  aligned : base % 8 = 0
  fits : base + xs.length < 2 ^ 64
  start : m.weakValidPointer block base = true
  get : ∀ i byte, xs[i]? = some byte →
    m.load .int8Unsigned block (Int.ofNat (base + i)) = some (.int byte.toUInt32)

namespace Region

variable {m later : Memory.State} {block : Block} {base : Nat} {xs : List UInt8}

/-- Reading the region is stable when another part of memory changes. -/
theorem transport (r : Region m block base xs) (same : m.AgreesAt later block) :
    Region later block base xs where
  aligned := r.aligned
  fits := r.fits
  start := by
    have h := r.start
    simp only [Memory.State.weakValidPointer, Memory.State.validPointer,
      Memory.State.hasPermission, Memory.State.permissionAt, same.currentPermission] at h
    exact h
  get i byte at_i := (same.load _ _).symm.trans (r.get i byte at_i)

/-- The original `data != end` comparison is defined, including when
`end` is the first byte after the payload. -/
theorem weak (r : Region m block base xs) {n : Nat} (within : n ≤ xs.length) :
    m.weakValidPointer block (Int.ofNat (base + n)) = true := by
  cases n with
  | zero => exact r.start
  | succ i =>
    have h : i < xs.length := within
    have valid := validPointer_of_load (r.get i _ (List.getElem?_eq_getElem h)) (by decide)
    unfold Memory.State.weakValidPointer
    rw [show Int.ofNat (base + i.succ) - 1 = Int.ofNat (base + i) by
      simp only [Int.ofNat_eq_natCast]; omega, valid, Bool.or_true]

/-- Moving a full word advances the pointer by eight and keeps alignment. -/
theorem advance (r : Region m block base xs) (enough : 8 ≤ xs.length) :
    Region m block (base + 8) (xs.drop 8) where
  aligned := by have := r.aligned; omega
  fits := by have := r.fits; rw [List.length_drop]; omega
  start := r.weak enough
  get i byte at_i := by
    rw [List.getElem?_drop] at at_i
    rw [Nat.add_assoc]
    exact r.get _ _ at_i

/-- The aligned Clight load has precisely the little-endian value of
the eight bytes copied into the local `uint64_t`. -/
theorem copy (r : Region m block base xs) (enough : 8 ≤ xs.length) :
    m.load .int64 block (Int.ofNat base) =
      some (.long (UInt64.ofNat (Memory.natOfBytes (xs.take 8)))) := by
  have size : (xs.take 8).length = Memory.chunkSize .int64 := by
    rw [List.length_take, Nat.min_eq_left enough]; rfl
  have aligned : Memory.aligned .int64 (Int.ofNat base) = true := by
    have := r.aligned
    apply decide_eq_true
    change (base : Int) % 8 = 0
    omega
  have copied := Memory.State.load_of_byteLoads (memory := m) (block := block) .int64
    size aligned (by
      intro i b at_i
      have below := (List.getElem?_eq_some_iff.mp at_i).1
      rw [size] at below
      change i < 8 at below
      rw [List.getElem?_take, ite_eq_left below] at at_i
      simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using r.get i b at_i)
  simpa only [Memory.decode, Memory.projectBytes_injectBytes] using copied

/-- The first unread byte after the last whole word. -/
def limit (base : Nat) (xs : List UInt8) : Nat :=
  base + xs.length / 8 * 8

theorem limit_advance (enough : 8 ≤ xs.length) :
    limit (base + 8) (xs.drop 8) = limit base xs := by
  unfold limit
  rw [List.length_drop]
  omega

/-- C compares the pointers in the same block using their byte offsets. -/
theorem more {p : CheckedProgram} {rt : Runtime.Interface}
    (r : Region m block base xs) :
    (clightModel p rt).binary .notEqual (.pointer block (UInt64.ofNat base)) bytePointer
      (.pointer block (UInt64.ofNat (limit base xs))) bytePointer m =
      some (Scalar.valueOfBool (decide (8 ≤ xs.length))) := by
  have endBound := Nat.div_mul_le_self xs.length 8
  have fits := r.fits
  have startNat := UInt64.toNat_ofNat_of_lt' (n := base) (by change base < 2^64; omega)
  have endNat := UInt64.toNat_ofNat_of_lt' (n := limit base xs)
    (by change limit base xs < 2^64; unfold limit; omega)
  have first : (Memory.scalarContext p.composites).weakValidPointer m block (UInt64.ofNat base) =
      true := by
    change m.weakValidPointer block (UInt64.ofNat base).toNat = true
    rw [startNat]
    exact r.start
  have last : (Memory.scalarContext p.composites).weakValidPointer m block
      (UInt64.ofNat (limit base xs)) = true := by
    change m.weakValidPointer block (UInt64.ofNat (limit base xs)).toNat = true
    rw [endNat]
    exact r.weak endBound
  have diff : Scalar.compareWord .unsigned .notEqual (UInt64.ofNat base)
      (UInt64.ofNat (limit base xs)) = decide (8 ≤ xs.length) := by
    change (!FixedWord.equal _ _) = _
    rw [ObjectBody.equal_decide UInt64.toBitVec_inj.mp]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rw [← UInt64.toNat_inj, startNat, endNat]
    unfold limit
    omega
  have classify : classifyCompare bytePointer bytePointer = .pointerPointer := rfl
  have ne : Scalar.comparisonOfOperation .notEqual = some .notEqual := rfl
  dsimp only [clightModel]
  simp [Scalar.binary, Scalar.compare, Scalar.pointerCompare, classify, ne, first, last, diff]

end Region
end CertiLean.Tactic.Header.Inline.ByteHash
