/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.CompCert.V318.Concrete.Memory.ByteRangeJoin
public import CertiLean.Contract.String.Copy
public import CertiLean.Simulation.Claim.StringData
public import CertiLean.Simulation.Contract

/-!
# UTF-8 character push

The LP64 model follows lean.h:1488 and object.cpp:2223 in Lean 4.37.
`StringPush` covers count one. `StringPush.counted` also covers shared and
persistent strings by copying before the write. The runtime code itself is
outside the proof. The result representation follows from the stores.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep)

/-- The room for one more character in the string at `b` with `size` bytes and the capacity `cap`: the block to
write in, and the memory. The inline path needs four free bytes and keeps the block. The cold path requests five,
adding the required size to the old capacity. It transfers the bytes including the old NUL before it frees the
input. `stringPushMemory` writes size and length. -/
def pushRoom (m : Memory.State) (b : Block) (size cap : Nat) :
    Option (Block × Memory.State) :=
  if size + 4 ≤ cap then some (b, m)
  else do
    let capacity := cap + size + 5
    guard (stringDataOffset + capacity < UInt64.size ∧ m.nextBlock ≠ b)
    -- object.cpp:2111 passes the old string byte size to lean_dealloc.
    guard (m.load .int64 b (-8) = some (.long (32 + UInt64.ofNat cap)))
    let cells ← m.loadBytes b stringDataOffset size
    let a ← m.malloc (stringDataOffset + capacity : Nat)
    let x ← a.store .int32 m.nextBlock 0 (.int Word32.one)
    let y ← x.store .int32 m.nextBlock 4 (.int stringHeaderWord)
    let z ← y.store .int64 m.nextBlock 16 (.long (UInt64.ofNat capacity))
    let copied ← z.storeBytes m.nextBlock stringDataOffset cells
    let out ← copied.mallocFree b
    return (m.nextBlock, out)

/-- The UTF-8 bytes of a single scalar replace the old terminator. -/
def stringPushMemory (m : Memory.State) (b : Block) (s : String) (c : Char)
    (cap : UInt64) : Option (Block × Memory.State) := do
  let t := String.singleton c
  let bytes := s.utf8ByteSize + t.utf8ByteSize
  let (dst, mem) ← pushRoom m b (s.utf8ByteSize + 1) cap.toNat
  let copied ← mem.storeBytes dst (stringDataOffset + s.utf8ByteSize : Nat)
    (Memory.injectBytes t.toUTF8.data.toList)
  let ended ← copied.store .int8Unsigned dst (stringDataOffset + bytes : Nat) (.int 0)
  let sized ← ended.store .int64 dst 8 (.long (UInt64.ofNat (bytes + 1)))
  let out ← sized.store .int64 dst 24 (.long (UInt64.ofNat (s.length + 1)))
  return (dst, out)

/-- Exclusive push growth also checks the allocation size in the executable model. -/
theorem stringPushMemory_wrongSize {m : Memory.State} {b : Block} {cap : UInt64} {s : String} {c : Char}
    (cold : ¬ s.utf8ByteSize + 1 + 4 ≤ cap.toNat)
    (wrong : m.load .int64 b (-8) ≠ some (.long (32 + cap))) :
    stringPushMemory m b s c cap = none := by
  unfold stringPushMemory
  simp [pushRoom, cold, wrong, guard, bind, failure]

/-- The call consumes an exclusive string and a Unicode scalar value. -/
def StringPush (vs : List Value) (m : Memory.State) (v : Value) (out : Memory.State) : Prop :=
  ∃ b s c cap dst, vs = [.pointer b Offset.zero, .int (Char.val c)] ∧
    stringRep.holds m s (.pointer b Offset.zero) ∧
    m.load .int32 b 0 = some (.int Word32.one) ∧ m.load .int64 b 16 = some (.long cap) ∧
    stringDataOffset + cap.toNat < UInt64.size ∧
    stringPushMemory m b s c cap = some (dst, out) ∧ v = .pointer dst Offset.zero

/-- The scalar, original string and capacity are determined by the input. -/
theorem StringPush.det {vs m v out w other}
    (h : StringPush vs m v out) (k : StringPush vs m w other) : v = w ∧ out = other := by
  obtain ⟨b,s,c,cap,d,rfl,hs,_,hc,_,run,rfl⟩ := h
  obtain ⟨_,_,_,_,_,eq,ht,_,hc',_,run',rfl⟩ := k
  simp only [List.cons.injEq, Value.pointer.injEq, Value.int.injEq, and_true] at eq
  obtain ⟨rfl, eq⟩ := eq
  cases Char.ext eq
  cases stringRep.functional _ _ _ _ hs ht
  cases hc.symm.trans hc'
  cases run.symm.trans run'
  exact ⟨rfl, rfl⟩

/-- Reading back a stored LP64 length or capacity recovers the original word. -/
private theorem read64 (word : UInt64) :
    Memory.decode .int64 (Memory.encode .int64 (.long word)) = .long word :=
  Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.uint64Type)
    (chunk := .int64) (value := .long word) (by rfl) trivial

/-- Both branches preserve the prefix and leave space for any UTF-8 scalar. -/
private theorem pushRoom_prefix {m mem : Memory.State} {b dst : Block} {s : String} {cap : UInt64}
    (hs : stringRep.holds m s (.pointer b Offset.zero))
    (rc : m.load .int32 b 0 = some (.int Word32.one))
    (capacity : m.load .int64 b 16 = some (.long cap))
    (fit : stringDataOffset + cap.toNat < UInt64.size)
    (run : pushRoom m b (s.utf8ByteSize + 1) cap.toNat = some (dst, mem)) :
    mem.load .int32 dst 0 = some (.int Word32.one) ∧
    mem.load .int32 dst 4 = some (.int stringHeaderWord) ∧
    (∃ k : UInt64, mem.load .int64 dst 16 = some (.long k) ∧
      s.utf8ByteSize + 1 + 4 ≤ k.toNat ∧ stringDataOffset + k.toNat < UInt64.size) ∧
    mem.loadBytes dst stringDataOffset s.utf8ByteSize =
      some (Memory.injectBytes s.toUTF8.data.toList) := by
  obtain ⟨_, eq, _, header, _, _, _, data, _⟩ := id hs
  cases eq
  unfold pushRoom at run
  split at run
  · cases run
    exact ⟨rc, header, ⟨cap, capacity, by assumption, fit⟩, data⟩
  · obtain ⟨_, guarded, rest⟩ := Option.bind_eq_some_iff.mp run
    have good : stringDataOffset + (cap.toNat + (s.utf8ByteSize + 1) + 5) < UInt64.size ∧
        m.nextBlock ≠ b := by
      unfold guard at guarded
      split at guarded
      · assumption
      · contradiction
    simp only [bind, Option.bind_eq_some_iff] at rest
    obtain ⟨_, _, cells, loaded, a, _, x, count, y, head, z, storeCap, copied, copy, out, free, ret⟩ :=
      rest
    cases ret
    have same := Memory.State.mallocFree_agreesAt_of_ne good.2 free
    have read32 (w : UInt32) :
        Memory.decode .int32 (Memory.encode .int32 (.int w)) = .int w :=
      Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType)
        (chunk := .int32) (value := .int w) (by rfl) (by rfl)
    refine ⟨?_, ?_, ⟨UInt64.ofNat (cap.toNat + (s.utf8ByteSize + 1) + 5), ?_, ?_, ?_⟩, ?_⟩
    · rw [← same.load, Memory.State.load_storeBytes_of_le copy (by decide),
        Memory.State.load_store_other_same_block storeCap (by decide),
        Memory.State.load_store_other_same_block head (by decide),
        Memory.State.load_store_same count, read32]
    · rw [← same.load, Memory.State.load_storeBytes_of_le copy (by decide),
        Memory.State.load_store_other_same_block storeCap (by decide),
        Memory.State.load_store_same head, read32]
    · rw [← same.load, Memory.State.load_storeBytes_of_le copy (by decide),
        Memory.State.load_store_same storeCap, read64]
    · rw [UInt64.toNat_ofNat_of_lt' (by have := good.1; omega)]
      omega
    · rw [UInt64.toNat_ofNat_of_lt' (by have := good.1; omega)]
      exact good.1
    · have read := Memory.State.loadBytes_storeBytes_same copy
      rw [Memory.State.length_of_loadBytes loaded] at read
      rw [← same.loadBytes, Memory.State.loadBytes_of_loadBytes_add read,
        ← Memory.State.loadBytes_of_loadBytes_add loaded, data]

/-- Every admitted push yields the original string followed by the given
character, in a block whose count remains one. This includes reallocation.
The stores leave the previous bytes intact, so the two byte ranges join. -/
theorem StringPush.result_rep {m out : Memory.State} {b : Block} {s : String} {c : Char} {v}
    (hs : stringRep.holds m s (.pointer b Offset.zero))
    (call : StringPush [.pointer b Offset.zero, .int c.val] m v out) :
    stringRep.holds out (s.push c) v ∧
      ∃ dst, v = .pointer dst Offset.zero ∧ out.load .int32 dst 0 = some (.int Word32.one) := by
  obtain ⟨_, _, _, cap, dst, eq, ht, rc, capacity, fit, run, rfl⟩ := call
  simp only [List.cons.injEq, Value.pointer.injEq, Value.int.injEq, and_true] at eq
  obtain ⟨rfl, eq⟩ := eq
  cases Char.ext eq
  cases stringRep.functional _ _ _ _ hs ht
  unfold stringPushMemory at run
  obtain ⟨⟨d, mem⟩, prepared, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨count, header, ⟨k, space, room, bound⟩, oldData⟩ :=
    pushRoom_prefix hs rc capacity fit prepared
  simp only [bind, Option.bind_eq_some_iff] at run
  obtain ⟨copied, copy, ended, last, sized, size, final, len, ret⟩ := run
  cases ret
  have kept (chunk : Clight.MemoryChunk) (off : Int)
      (apart : off + Int.ofNat (Memory.chunkSize chunk) ≤ 8 ∨
        (16 ≤ off ∧ off + Int.ofNat (Memory.chunkSize chunk) ≤ 24)) :
      out.load chunk dst off = mem.load chunk dst off := by
    have width : Memory.chunkSize .int64 = 8 := rfl
    simp only [Int.ofNat_eq_natCast] at apart
    rw [Memory.State.load_store_other_same_block len (by right; simp only [Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block size
        (by simp only [width, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block last
        (by right; simp only [stringDataOffset, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_storeBytes_of_le copy
        (by simp only [stringDataOffset, Int.ofNat_eq_natCast]; omega)]
  have width := c.utf8Size_le_four
  rw [String.push_eq_append]
  refine ⟨⟨dst, rfl, ?_, ?_, ?_, ⟨k, ?_, ?_⟩, ?_, ?_, ?_⟩, dst, rfl, ?_⟩
  · rw [String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    omega
  · rw [kept _ _ (by decide), header]
  · rw [Memory.State.load_store_other_same_block len (by decide),
      Memory.State.load_store_same size, read64, String.utf8ByteSize_append]
  · rw [kept _ _ (by decide), space]
  · rw [String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    omega
  · rw [Memory.State.load_store_same len, read64, String.length_append, String.length_singleton]
  · rw [String.utf8ByteSize_append, Memory.State.loadBytes_store_of_ge len (by decide),
      Memory.State.loadBytes_store_of_ge size (by decide),
      Memory.State.loadBytes_store_of_le last (by omega)]
    have left := (Memory.State.loadBytes_storeBytes_of_le
      (readOffset := stringDataOffset) (count := s.utf8ByteSize) copy (by omega)).trans oldData
    have right := Memory.State.loadBytes_storeBytes_same copy
    have n : (Memory.injectBytes (String.singleton c).toUTF8.data.toList).length =
        (String.singleton c).utf8ByteSize := by simp [Memory.injectBytes, List.utf8Encode_singleton]
    rw [n, Int.natCast_add] at right
    rw [Memory.State.loadBytes_append left right]
    simp [Memory.injectBytes]
  · rw [String.utf8ByteSize_append,
      Memory.State.load_store_other_same_block len
        (by left; simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_other_same_block size
        (by left; simp only [Memory.chunkSize, stringDataOffset, Int.ofNat_eq_natCast]; omega),
      Memory.State.load_store_same last,
      Memory.decode_encode_of_canonical
        (type := .int .i8 .unsigned Clight.noAttr) (chunk := .int8Unsigned)
        (value := .int 0) (by rfl)
        (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend])]
  · rw [kept _ _ (by decide), count]


/-- The fast path of Lean 4.37.0 lean.h:1488-1518 with four bytes of room. -/
theorem StringPush.of_stores {m copied ended sized out : Memory.State} {b : Block}
    {s : String} {c : Char} {cap : UInt64}
    (hs : stringRep.holds m s (.pointer b Offset.zero))
    (one : m.load .int32 b 0 = some (.int Word32.one))
    (capacity : m.load .int64 b 16 = some (.long cap))
    (fits : stringDataOffset + cap.toNat < UInt64.size)
    (enough : s.utf8ByteSize + 1 + 4 ≤ cap.toNat)
    (copy : m.storeBytes b (stringDataOffset + s.utf8ByteSize : Nat)
      (Memory.injectBytes (String.singleton c).toUTF8.data.toList) = some copied)
    (zero : copied.store .int8Unsigned b
      (stringDataOffset + (s.utf8ByteSize + (String.singleton c).utf8ByteSize) : Nat)
      (.int 0) = some ended)
    (size : ended.store .int64 b 8
      (.long (UInt64.ofNat (s.utf8ByteSize + (String.singleton c).utf8ByteSize + 1))) = some sized)
    (len : sized.store .int64 b 24 (.long (UInt64.ofNat (s.length + 1))) = some out) :
    StringPush [.pointer b Offset.zero, .int c.val] m (.pointer b Offset.zero) out := by
  refine ⟨_, _, _, _, _, rfl, hs, one, capacity, fits, ?_, rfl⟩
  simp only [stringPushMemory, pushRoom, ite_eq_left enough, bind, Option.bind_some, copy, zero, size, len]
  rfl

/-- Lean 4.37.0 lean.h:1488-1518 and object.cpp:2223-2232. The inline and exclusive
growth paths use the same character stores as a push on the fresh copy. -/
def StringPush.counted (vs : List Value) (m : Memory.State) (v : Value) (out : Memory.State) : Prop :=
  StringPush vs m v out ∨ StringAfterCopy .push StringPush vs m v out

/-- The C signature of the inline lean_string_push call. -/
def stringPushEntry : Entry where
  spec := ⟨"lean_string_push",
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context, ScalarClight.uint32Type],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := StringPush.counted

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
