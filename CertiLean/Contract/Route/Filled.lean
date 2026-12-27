/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarAlloc

/-! # Readback while a constructor's scalar fields are being initialized -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Correspondence

/-- Initialized slots relative to their own area. A partial last word starts zeroed. -/
structure ScalarMask where
  words : Nat → Bool
  bytes : Nat → Bool

namespace ScalarMask

def initial (size : Nat) : ScalarMask :=
  ⟨fun _ => false, fun i => decide (size / 8 * 8 ≤ i)⟩

def store (m : ScalarMask) (start width : Nat) : ScalarMask :=
  { m with bytes := fun i => m.bytes i || decide (start ≤ i ∧ i < start + width) }

def setWord (m : ScalarMask) (slot : Nat) : ScalarMask :=
  { m with words := fun i => m.words i || decide (i = slot) }

def covers (m : ScalarMask) (words bytes : Nat) : Bool :=
  (List.range words).all m.words && (List.range bytes).all m.bytes

end ScalarMask

/-- Readback restricted to the fields already initialized in one block. -/
structure ScalarReads (m : ScalarMask) (fields : List SourceValue) (words : List UInt64)
    (bytes : List UInt8) (memory : Memory.State) (block : Block) : Prop where
  word : ∀ i w, words[i]? = some w → m.words i = true →
    memory.load .int64 block (Int.ofNat (8 + 8 * (fields.length + i))) = some (.long w)
  byte : ∀ i b, bytes[i]? = some b → m.bytes i = true →
    memory.load .int8Unsigned block (Int.ofNat (8 + 8 * (fields.length + words.length) + i)) =
      some (.int b.toUInt32)

namespace ScalarReads

variable {m : ScalarMask} {fields : List SourceValue} {words : List UInt64}
  {bytes : List UInt8} {mem out : Memory.State} {block : Block} {ce : CompositeEnvironment}

theorem close (r : ScalarReads m fields words bytes mem block)
    (all : m.covers words.length bytes.length = true) :
    ConstructorScalarRelation fields words bytes mem block := by
  simp only [ScalarMask.covers, Bool.and_eq_true, List.all_eq_true, List.mem_range] at all
  exact ⟨fun i w h => r.word i w h (all.1 i (List.getElem?_eq_some_iff.mp h).1),
    fun i b h => r.byte i b h (all.2 i (List.getElem?_eq_some_iff.mp h).1)⟩

/-- Allocation initializes precisely the trailing partial word required by the initial mask. -/
theorem of_constructor {tag n s : Nat}
    (alloc : ConstructorAllocationMemory mem out tag fields.length n s) :
    ScalarReads (.initial s) fields (List.replicate n 0) (List.replicate s 0) out mem.nextBlock := by
  constructor
  · simp [ScalarMask.initial]
  intro i b field covered
  obtain ⟨inside, rfl⟩ : i < s ∧ (0 : UInt8) = b := by
    simpa [List.getElem?_replicate] using field
  simp only [ScalarMask.initial, decide_eq_true_eq] at covered
  obtain ⟨_, _, allocated, rc, header⟩ := alloc.exists_stores
  simp only [constructorBlockMemory, Option.bind_eq_some_iff] at allocated
  obtain ⟨_, _, last⟩ := allocated
  have rounded : alignObjectSize (constructorAllocationBytes fields.length n s) =
      Int.ofNat (8 + 8 * (fields.length + n) + s / 8 * 8) + 8 := by
    unfold alignObjectSize constructorAllocationBytes constructorScalarBytes
    simp only [Int.ofNat_eq_natCast]
    split <;> omega
  rw [rounded, ite_eq_left (by
    unfold constructorAllocationBytes constructorScalarBytes
    simp only [Int.ofNat_eq_natCast]
    omega), Int.add_sub_cancel] at last
  have pos : Int.ofNat (8 + 8 * (fields.length + n) + i) =
      Int.ofNat (8 + 8 * (fields.length + n) + s / 8 * 8) + ((i - s / 8 * 8 : Nat) : Int) := by
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [List.length_replicate, pos,
    Memory.State.load_store_other_same_block header
      (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega),
    Memory.State.load_store_other_same_block rc
      (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega),
    Memory.State.load_int8Unsigned_store last encode_int64_zero (i - s / 8 * 8) (by simp; omega)]
  simp only [List.getElem_replicate]

theorem store {start : Nat} {data : List UInt8} {type : ScalarFieldType} {value : Value}
    (r : ScalarReads m fields words bytes mem block)
    (fit : 8 * (fields.length + words.length) + start < UInt32.size)
    (encoded : Memory.encode (ScalarSetRuntimeLayer.valueChunk type) value = Memory.injectBytes data)
    (assignment : Memory.assign ce (ScalarSetHeaderClight.clightValueType type) mem block
      (ScalarSetRuntimeLayer.scalarOffset (8 * (fields.length + words.length) + start))
      .full value out) :
    ScalarReads (m.store start data.length) fields words (writeBytes bytes start data) out block := by
  have stored := ScalarSetRuntimeLayer.scalarAssignment_store fit assignment
  have size : Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk type) = data.length := by
    rw [← Memory.encode_length _ value, encoded]
    simp [Memory.injectBytes]
  constructor
  · intro i w h known
    have := (List.getElem?_eq_some_iff.mp h).1
    rw [Memory.State.load_store_other_same_block stored
      (by rw [size]; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact r.word i w h known
  intro i b h known
  simp only [writeBytes, List.getElem?_mapIdx] at h
  cases old : bytes[i]? with
  | none => simp [old] at h
  | some x =>
    simp only [old, Option.map_some, Option.some.injEq] at h
    split at h
    · have bound : i - start < data.length := by omega
      rw [List.getElem?_eq_getElem bound, Option.getD_some] at h
      have pos : Int.ofNat (8 + 8 * (fields.length + words.length) + i) =
          Int.ofNat (8 + (8 * (fields.length + words.length) + start)) + ((i - start : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [pos, Memory.State.load_int8Unsigned_store stored encoded (i - start) bound, h]
    · rename_i outside
      rw [Memory.State.load_store_other_same_block stored
        (by rw [size]; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
      subst b
      exact r.byte i x old (by simpa [ScalarMask.store, outside] using known)

theorem setWord {slot : Nat} {value : UInt64}
    (r : ScalarReads m fields words bytes mem block)
    (inside : slot < words.length) (fit : fields.length + slot < UInt32.size)
    (assignment : Memory.assign ce (InitializationHeaderClight.sizeType LP64ClightContext.context)
      mem block (Layout.constructorObjectFieldOffset (fields.length + slot)) .full (.long value) out) :
    ScalarReads (m.setWord slot) fields (words.set slot value) bytes out block := by
  have stored := ScalarSetRuntimeLayer.usizeAssignment_store fit assignment
  constructor
  · intro i w h known
    by_cases same : i = slot
    · subst i
      rw [List.getElem?_set_self inside] at h
      apply (WordsRead.none mem block).storeWord stored
      simpa [Runtime.setWord] using h
    rw [List.getElem?_set_ne (Ne.symm same)] at h
    rw [Memory.State.load_store_other_same_block stored
      (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact r.word i w h (by simpa [ScalarMask.setWord, same] using known)
  · intro i b h known
    rw [List.length_set, Memory.State.load_store_other_same_block stored
      (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
    exact r.byte i b h known

theorem agrees (r : ScalarReads m fields words bytes mem block) (h : mem.AgreesAt out block) :
    ScalarReads m fields words bytes out block where
  word i w found known := by rw [← h.load]; exact r.word i w found known
  byte i b found known := by rw [← h.load]; exact r.byte i b found known

end ScalarReads

open Lean.Compiler.LCNF

/-- All constructors are readable except the one named by the local. Its field counts
are fixed by the allocation and its initialized slots are readable. -/
def ScalarsBut (x : Lean.FVarId) (info : CtorInfo) (mask : ScalarMask)
    (a : BlockAllocation) (s : CertiLean.Runtime.State) (mem : Memory.State) : Prop :=
  ∃ addr obj fields words bytes,
    s.read x = some (.heap addr) ∧ s.heap addr = some obj ∧
    obj.payload = .constructor fields words bytes ∧
    fields.length = info.size ∧ words.length = info.usize ∧ bytes.length = info.ssize ∧
    ScalarReads mask fields words bytes mem (a.embedding addr) ∧
    ∀ other o fs ws bs, other ≠ addr → s.heap other = some o →
      o.payload = .constructor fs ws bs →
      ConstructorScalarRelation fs ws bs mem (a.embedding other)

namespace ScalarsBut

variable {x : Lean.FVarId} {info : CtorInfo} {mask : ScalarMask}
    {a : BlockAllocation} {s : CertiLean.Runtime.State} {mem out : Memory.State}

theorem close (r : ScalarsBut x info mask a s mem)
    (all : mask.covers info.usize info.ssize = true) :
    EmbeddedConstructorScalarHeapRelation a.embedding s.heap mem := by
  obtain ⟨addr, obj, fields, words, bytes, _, lookup, payload, _, nw, nb, reads, rest⟩ := r
  intro other o fs ws bs found kind
  by_cases eq : other = addr
  · subst other
    rw [lookup] at found
    cases found
    rw [payload] at kind
    cases kind
    exact reads.close (by rwa [nw, nb])
  exact rest other o fs ws bs eq found kind

/-- After the constructor and its object-field setters, the old blocks are framed and
the fresh block still has its initial readback. -/
theorem of_constructor {fields : List SourceValue} {later : BlockAllocation}
    (ready : EmbeddedConstructorScalarHeapRelation a.embedding s.heap mem)
    (arity : fields.length = info.size)
    (reads : ScalarReads (.initial info.ssize) fields (List.replicate info.usize 0)
      (List.replicate info.ssize 0) out (later.embedding s.next))
    (ext : a.Extends later)
    (frame : ∀ addr obj, s.heap addr = some obj →
      addr < a.sourceNext ∧ mem.AgreesAt out (a.embedding addr)) :
    ScalarsBut x info (.initial info.ssize) later
      ((s.allocateConstructor info fields).1.write x (.heap s.next)) out := by
  refine ⟨s.next, _, fields, List.replicate info.usize 0, List.replicate info.ssize 0,
    by rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl],
    s.allocateConstructor_lookup info fields, rfl, arity, List.length_replicate ..,
    List.length_replicate .., reads, ?_⟩
  intro other o fs ws bs ne found kind
  change (s.heap.insert s.next _) other = some o at found
  rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] at found
  obtain ⟨lt, same⟩ := frame other o found
  rw [ext.toBlock_eq lt]
  exact (ready other o fs ws bs found kind).ofAgreesAt same

/-- Replacing the local's payload leaves readback of the other blocks intact. -/
theorem store {addr : SourceAddress} {replacement : SourceHeapObject}
    {next : ScalarMask} {fs : List SourceValue} {ws : List UInt64} {bs : List UInt8}
    (r : ScalarsBut x info mask a s mem)
    (read : s.read x = some (.heap addr))
    (payload : replacement.payload = .constructor fs ws bs)
    (nf : fs.length = info.size) (nw : ws.length = info.usize) (nb : bs.length = info.ssize)
    (reads : ScalarReads next fs ws bs out (a.embedding addr))
    (frame : ∀ other o, other ≠ addr → s.heap other = some o →
      mem.AgreesAt out (a.embedding other)) :
    ScalarsBut x info next a (s.replaceObject addr replacement) out := by
  obtain ⟨old, _, _, _, _, same, _, _, _, _, _, _, rest⟩ := r
  rw [read] at same
  cases same
  refine ⟨addr, replacement, fs, ws, bs, read, CertiLean.Runtime.Heap.insert_self ..,
    payload, nf, nw, nb, reads, ?_⟩
  intro other o fields words bytes ne found kind
  change (s.heap.insert addr replacement) other = some o at found
  rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ ne] at found
  exact (rest other o fields words bytes ne found kind).ofAgreesAt (frame other o ne found)

variable {addr : SourceAddress} {later : CertiLean.Runtime.State} {ce : CompositeEnvironment}

theorem scalarSet {blocks : SourceAddress → Block} {idx start : Nat}
    {scalar : SourceScalar} {ty : Lean.Expr} {field : ScalarFieldType} {target : Value}
    (r : ScalarsBut x info mask a s mem)
    (read : s.read x = some (.heap addr))
    (below : ∀ other o, s.heap other = some o → other < a.sourceNext)
    (step : CertiLean.Runtime.ScalarSet .little (.heap addr) idx start (.scalar scalar) ty s later)
    (typed : field.supported.expr = ty)
    (rel : ValueRelation blocks (.scalar scalar) target)
    (fit : 8 * idx + start < UInt32.size)
    (assignment : Memory.assign ce (ScalarSetHeaderClight.clightValueType field)
      mem (a.embedding addr) (ScalarSetRuntimeLayer.scalarOffset (8 * idx + start))
      .full target out) :
    ScalarsBut x info (mask.store start ((CertiLean.scalarByteWidth? ty).getD 0)) a later out := by
  have orig := r
  obtain ⟨old, obj, fs, ws, bs, same, found, kind, nf, nw, nb, reads, _⟩ := r
  rw [read] at same
  cases same
  cases step with
  | constructor lookup payload index typeMatch stored bound =>
    rw [found] at lookup
    cases lookup
    rw [kind] at payload
    cases payload
    subst idx
    have encoded := rel.encode_storedBytes (type := field) (by rw [typed]; exact typeMatch) stored
    have after := reads.store fit encoded assignment
    have width : (CertiLean.scalarByteWidth? ty).getD 0 =
        Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk field) := by
      subst ty
      cases field <;> rfl
    rw [width, ← Memory.encode_length _ target, encoded]
    simp only [Memory.injectBytes, List.length_map]
    exact orig.store read (withScalarBytes_payload obj kind bound) nf nw
      ((length_writeBytes ..).trans nb) after fun other o ne h =>
        Memory.State.store_agreesAt_of_ne (BlockEmbedding.ne_of_heapBelow below found h ne)
          (ScalarSetRuntimeLayer.scalarAssignment_store fit assignment)

theorem usizeSet {idx : Nat} {value : UInt64}
    (r : ScalarsBut x info mask a s mem)
    (read : s.read x = some (.heap addr))
    (below : ∀ other o, s.heap other = some o → other < a.sourceNext)
    (step : CertiLean.Runtime.USizeSet (.heap addr) idx (.scalar (.usize value)) s later)
    (fit : idx < UInt32.size)
    (assignment : Memory.assign ce (InitializationHeaderClight.sizeType LP64ClightContext.context)
      mem (a.embedding addr) (Layout.constructorObjectFieldOffset idx) .full (.long value) out) :
    ScalarsBut x info (mask.setWord (idx - info.size)) a later out := by
  have orig := r
  obtain ⟨old, obj, fs, ws, bs, same, found, kind, nf, nw, nb, reads, _⟩ := r
  rw [read] at same
  cases same
  cases step with
  | constructor lookup payload base inside =>
    rw [found] at lookup
    cases lookup
    rw [kind] at payload
    cases payload
    obtain ⟨slot, rfl⟩ := Nat.exists_eq_add_of_le base
    rw [← nf, Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left] at inside
    exact orig.store read (withUSizeField_payload obj kind slot value) nf
      ((List.length_set ..).trans nw) nb (reads.setWord inside fit assignment) fun other o ne h =>
        Memory.State.store_agreesAt_of_ne (BlockEmbedding.ne_of_heapBelow below found h ne)
          (ScalarSetRuntimeLayer.usizeAssignment_store fit assignment)


theorem transport {a' : BlockAllocation}
    (r : ScalarsBut x info mask a s mem)
    (below : ∀ addr obj, s.heap addr = some obj → addr < a.sourceNext)
    (valid : ∀ addr obj, s.heap addr = some obj → mem.validBlock (a.embedding addr))
    (ext : a.Extends a') (frame : mem.PreservesExistingBlocks out) :
    ScalarsBut x info mask a' s out := by
  obtain ⟨addr, obj, fs, ws, bs, read, found, payload, nf, nw, nb, reads, rest⟩ := r
  refine ⟨addr, obj, fs, ws, bs, read, found, payload, nf, nw, nb, ?_, ?_⟩
  · rw [ext.toBlock_eq (below _ _ found)]
    exact reads.agrees (frame.agrees _ (valid _ _ found))
  intro other o fields words bytes ne h kind
  rw [ext.toBlock_eq (below _ _ h)]
  exact (rest other o fields words bytes ne h kind).ofAgreesAt (frame.agrees _ (valid _ _ h))

end ScalarsBut

/-- The additional readback law for a setter on the local being filled. -/
def FillsSlots (x : Lean.FVarId) (update : CtorInfo → ScalarMask → ScalarMask)
    (a : BlockAllocation) (s : CertiLean.Runtime.State) (mem : Memory.State)
    (a' : BlockAllocation) (s' : CertiLean.Runtime.State) (out : Memory.State) : Prop :=
  ∀ info mask, ScalarsBut x info mask a s mem → ScalarsBut x info (update info mask) a' s' out

def ScalarMask.scalar (offset : Nat) (ty : Lean.Expr) (_ : CtorInfo) (mask : ScalarMask) :=
  mask.store offset ((CertiLean.scalarByteWidth? ty).getD 0)

def ScalarMask.usize (index : Nat) (info : CtorInfo) (mask : ScalarMask) :=
  mask.setWord (index - info.size)


end CertiLean.CompCert.V318.Concrete.Runtime
