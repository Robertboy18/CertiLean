/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.CompCert.V318.Concrete.Memory.ByteLoad
import CertiLean.Simulation.Contract
import CertiLean.Source.Claim.ArrayRep
import CertiLean.Source.Claim.ScalarArray

/-!
# LP64 scalar array reads

The `lean_sarray_object` header stores the element count at offset 8. Its data
start at offset 24. `lean_byte_array_uget` loads an unsigned byte and
`lean_float_array_uget` loads a double at an eight-byte stride. Each `fget`
unboxes the index and delegates to `uget`. The single read model below proves
the rules of both layouts and both ways of passing the index.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (MemRep arrayDataOffset)
open CertiLean.Source.Model (ScalarKind ScalarIndex)

namespace CertiLean.Source.Model.ScalarKind

/-- Byte offset relative to `m_data`. -/
abbrev offset : ScalarKind → Nat → Nat
  | .byte, n => n
  | .float, n => 8 * n

/-- The element count fits whenever the entire allocation fits. -/
theorem size_lt {k : ScalarKind} {n : Nat} (fits : arrayDataOffset + k.offset n < UInt64.size) :
    n < UInt64.size := by
  cases k <;> simp only [offset] at fits <;> omega

/-- Memory chunk of one element in the LP64 layout. -/
abbrev chunk : ScalarKind → Clight.MemoryChunk
  | .byte => .int8Unsigned
  | .float => .float64

/-- A C value with the bits of one element. -/
abbrev value : (k : ScalarKind) → k.Element → Value
  | .byte, x => .int x.toUInt32
  | .float, x => .float x

/-- Extract the bits of a load, defaulting to zero outside the representation. -/
def unpack : (k : ScalarKind) → Option Value → k.Element
  | .byte, some (.int x) => x.toUInt8
  | .byte, _ => (0 : UInt8)
  | .float, some (.float x) => x
  | .float, _ => (0 : UInt64)

/-- Both kinds of element survive a load with all their bits intact. -/
theorem unpack_value (k : ScalarKind) (x : k.Element) : k.unpack (some (k.value x)) = x := by
  cases k with
  | byte => exact UInt8.toUInt8_toUInt32 _
  | float => rfl

/-- A readable scalar array is determined by its size word and its element loads. -/
def rep (k : ScalarKind) : MemRep (List k.Element) where
  holds memory xs v := ∃ block, v = .pointer block Offset.zero ∧
    arrayDataOffset + k.offset xs.length < UInt64.size ∧
    memory.load .int64 block 8 = some (.long (UInt64.ofNat xs.length)) ∧
    ∀ i x, xs[i]? = some x →
      memory.load k.chunk block (Int.ofNat (arrayDataOffset + k.offset i)) = some (k.value x)
  functional := by
    rintro memory xs ys v ⟨b, rfl, fits, size, data⟩ ⟨c, same, fits', size', data'⟩
    obtain rfl := (Value.pointer.inj same).1
    rw [size] at size'
    have lengths := congrArg UInt64.toNat (Value.long.inj (Option.some.inj size'))
    rw [UInt64.toNat_ofNat_of_lt' (size_lt fits), UInt64.toNat_ofNat_of_lt' (size_lt fits')]
      at lengths
    refine List.ext_getElem lengths fun i h h' => ?_
    have sameLoad := (data i _ (List.getElem?_eq_getElem h)).symm.trans
      (data' i _ (List.getElem?_eq_getElem h'))
    exact (unpack_value k _).symm.trans ((congrArg k.unpack sameLoad).trans (unpack_value k _))

/-- Read the element at the stride of the layout. -/
def load (k : ScalarKind) (memory : Memory.State) (block : Block) (i : Nat) : k.Element :=
  k.unpack (memory.load k.chunk block (Int.ofNat (arrayDataOffset + k.offset i)))

/-- Loading every live element recovers the represented list exactly. -/
theorem rep_loaded {k : ScalarKind} {memory : Memory.State} {xs : List k.Element} {v : Value}
    (holds : k.rep.holds memory xs v) :
    ∃ block, v = .pointer block Offset.zero ∧ ∃ size : UInt64,
      memory.load .int64 block 8 = some (.long size) ∧
        (List.range size.toNat).map (k.load memory block) = xs := by
  obtain ⟨b, rfl, fits, size, data⟩ := holds
  refine ⟨b, rfl, _, size, ?_⟩
  rw [UInt64.toNat_ofNat_of_lt' (size_lt fits)]
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [List.getElem_map, List.getElem_range, load, data i _ (List.getElem?_eq_getElem h'),
    unpack_value]

/-- The size and payload are recovered by loads on a single block. -/
theorem holds_agrees {k : ScalarKind} {m out : Memory.State} {b : Block} {xs : List k.Element}
    (held : k.rep.holds m xs (.pointer b Offset.zero)) (same : m.AgreesAt out b) :
    k.rep.holds out xs (.pointer b Offset.zero) := by
  obtain ⟨_, eq, fits, sized, data⟩ := held
  cases eq
  refine ⟨_, rfl, fits, ?_, fun i x got => ?_⟩
  · rw [← same.load]; exact sized
  · rw [← same.load]; exact data i x got

/-- A reference-count store misses the size word and every initialized element,
including in the block whose count changes. -/
theorem holds_store_count {k : ScalarKind} {m out : Memory.State} {b : Block} {v r : Value}
    {xs : List k.Element} (store : m.store .int32 b 0 r = some out)
    (held : k.rep.holds m xs v) : k.rep.holds out xs v := by
  obtain ⟨block, rfl, fits, sized, data⟩ := held
  refine ⟨_, rfl, fits, ?_, fun i x got => ?_⟩
  · rw [Memory.State.load_store_count store _ _ (by decide)]
    exact sized
  · rw [Memory.State.load_store_count store _ _ (by simp [arrayDataOffset]; omega)]
    exact data i x got

end CertiLean.Source.Model.ScalarKind

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- The index that the word of a scalar object holds (`lean_unbox`, the word divided by 2), `0`
for a value that is not a word. -/
def unboxedWord : Value → Nat
  | .long word => word.toNat / 2
  | _ => 0

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

namespace CertiLean.Source.Model.ScalarIndex

/-- The C type of an index parameter, and of the result of a size function. -/
def type : ScalarIndex → Clight.CType
  | .boxed => RuntimeHeaderClight.objectPointerType LP64ClightContext.context
  | .word => ScalarClight.sizeType LP64ClightContext.context

/-- A number passed as `lean_box(i)` or as an unsigned machine word. -/
def encode : ScalarIndex → Nat → Value
  | .boxed, i => .long (taggedWord i)
  | .word, i => .long (UInt64.ofNat i)

/-- Only object indices are unboxed. -/
def decode : ScalarIndex → Value → Nat
  | .boxed, value => Contract.unboxedWord value
  | .word, .long bits => bits.toNat
  | _, _ => 0

/-- The bounds of the two representations prevent truncation. -/
theorem decode_encode {idx : ScalarIndex} {i : Nat} (small : i < idx.limit) :
    idx.decode (idx.encode i) = i := by
  cases idx with
  | boxed =>
    simp only [decode, encode, Contract.unboxedWord, MpzGhost.taggedWord_toNat small]
    omega
  | word => exact UInt64.toNat_ofNat_of_lt' small

end CertiLean.Source.Model.ScalarIndex

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

variable {k : ScalarKind}

/-- Array, indices, result and unchanged memory of one read. -/
def Read (k : ScalarKind) (idx : ScalarIndex) (read : List k.Element → List Nat → Option Value)
    (arguments : List Value) (m : Memory.State) (result : Value) (m' : Memory.State) : Prop :=
  ∃ x xs is, arguments = x :: is.map idx.encode ∧ k.rep.holds m xs x ∧
    (∀ i ∈ is, i < idx.limit) ∧ read xs is = some result ∧ m' = m

/-- C signature and read rule at any MPZ ghost. -/
def entry (k : ScalarKind) (idx : ScalarIndex) (symbol : String) (resultType : Clight.CType)
    (arity : Nat) (read : List k.Element → List Nat → Option Value) : Entry where
  spec := ⟨symbol, RuntimeHeaderClight.objectPointerType LP64ClightContext.context ::
    List.replicate arity idx.type, resultType⟩
  rule _ := Read k idx read

/-- A size function returns the element count in the form `form`, when it fits. -/
def size (k : ScalarKind) (form : ScalarIndex) (xs : List k.Element) : List Nat → Option Value
  | [] => if xs.length < form.limit then some (form.encode xs.length) else none
  | _ :: _ => none

/-- C signature and rule of a size function: no index, and the element count in the form `form`. -/
def sizeEntry (k : ScalarKind) (form : ScalarIndex) (symbol : String) : Entry :=
  entry k form symbol form.type 0 (size k form)

/-- Both element accessors require exactly one in-bounds index. -/
def get (k : ScalarKind) (xs : List k.Element) : List Nat → Option Value
  | [i] => xs[i]?.map k.value
  | _ => none

/-- Read `m_size`, use the layout's stride and decode the supplied indices. -/
def model (k : ScalarKind) (idx : ScalarIndex) (read : List k.Element → List Nat → Option Value)
    (m : Memory.State) : List Value → Option Value
  | .pointer b _ :: args =>
    match m.load .int64 b 8 with
    | some (.long n) => read ((List.range n.toNat).map (k.load m b)) (args.map idx.decode)
    | _ => none
  | _ => none

/-- The model returns the specified result for every represented array and legal index list.
The memory before and after the call is identical. -/
theorem read_model {idx : ScalarIndex} {read : List k.Element → List Nat → Option Value}
    {m : Memory.State} {x : Value} {xs : List k.Element} {is : List Nat} {v : Value}
    (holds : k.rep.holds m xs x) (small : ∀ i ∈ is, i < idx.limit)
    (reads : read xs is = some v) :
    model k idx read m (x :: is.map idx.encode) = some v ∧
      Read k idx read (x :: is.map idx.encode) m v m := by
  refine ⟨?_, x, xs, is, rfl, holds, small, reads, rfl⟩
  obtain ⟨b, rfl, n, size, data⟩ := ScalarKind.rep_loaded holds
  have indices : (is.map idx.encode).map idx.decode = is := by
    refine List.ext_getElem (by simp) fun i _ h => ?_
    simp only [List.getElem_map, ScalarIndex.decode_encode (small _ (List.getElem_mem h))]
  simp only [model, size, data, indices, reads]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
