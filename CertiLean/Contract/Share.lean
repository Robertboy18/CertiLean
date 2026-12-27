/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.Share
public import CertiLean.Simulation.Concrete.Layers.RefCount

/-!
# `lean_mark_mt` on the Clight memory

The rule `MarkRun` is the loop of `lean_mark_mt` (Lean 4.37.0 object.cpp:680-742): it takes the last
entry of its buffer, skips a tagged value and an object that is not of one thread, and otherwise
writes the shared count and adds the children of the object. It writes the count word of the objects that it
marks and nothing else.

The rule covers the objects whose children the loop reads from the block itself. It has no case for an
unfinished task (its count is never one of one thread, `alloc_task`, object.cpp:1190) and none for an
external object of a class that holds Lean objects (the event-loop handles, which are created
thread-shared, uv/timer.cpp:110, uv/signal.cpp:149, uv/tcp.cpp:93, uv/udp.cpp:77).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime
open RefCountRuntimeLayer (classWord)

/-- Whether the count word `rc` is one of a single thread for `lean_mark_mt` (`is_unshared`, object.cpp:543): a positive
count. An overflowed count (`rc ≤ LEAN_RC_STUCK_ST`) is one too, and the rule has no case for it. -/
def OneThread (rc : Int32) : Prop := 0 < rc.toInt

/-- The count word after the mark (object.cpp:697): `-rc`, or `LEAN_RC_STICKY` when `-rc ≤ LEAN_RC_STICKY_DROP`. -/
def markedCount (rc : Int32) : Int32 :=
  if -rc ≤ RcModel.LEAN_RC_STICKY_DROP then RcModel.LEAN_RC_STICKY else -rc

/-- The 8-byte words of the block from word `index` on (the word 0 is the header). -/
def WordsAt (memory : Memory.State) (block : Block) (index : Nat) (words : List Value) : Prop :=
  ∀ i word, words[i]? = some word →
    memory.load .int64 block (Int.ofNat (8 + 8 * (index + i))) = some word

/-- A pointer field that may be null, as the list of what the loop adds for it. -/
def OptionalWord (memory : Memory.State) (block : Block) (offset : Int) (words : List Value) : Prop :=
  ∃ word, memory.load .int64 block offset = some word ∧
    words = if word = .long 0 then [] else [word]

/-- The tag of a special object. -/
def TagAt (memory : Memory.State) (block : Block) (tag : Nat) : Prop :=
  Memory.dereference ProjectionHeaderClight.signedIntType memory block
    Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int (UInt32.ofNat tag))

/-- **The entries that the loop adds for the object at `block`** (object.cpp:698-740), in the order of the C code. -/
inductive MarkFields (memory : Memory.State) (block : Block) : List Value → Prop
  | constructor {tag : Nat} {words : List Value} (read : TagAt memory block tag)
      (fit : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (count : Memory.dereference ProjectionHeaderClight.signedIntType memory block
        Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) (.int (UInt32.ofNat words.length)))
      (small : words.length < UInt32.size) (held : WordsAt memory block 0 words) :
      MarkFields memory block words
  /-- Scalar arrays, strings and big numbers hold no object, and neither does an external object of a plain class. -/
  | leaf {kind : SpecialTag} (none : kind = .scalarArray ∨ kind = .string ∨ kind = .mpz ∨ kind = .external)
      (read : TagAt memory block kind.encode)
      (plain : kind = .external → ∃ cls, PlainClass cls ∧ memory.load .int64 block 8 = some (classWord cls)) :
      MarkFields memory block []
  | closure {words : List Value} (read : TagAt memory block (SpecialTag.encode .closure))
      (count : memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat words.length)))
      (small : words.length < UInt32.size) (held : WordsAt memory block 2 words) :
      MarkFields memory block words
  | array {size : UInt64} {words : List Value} (read : TagAt memory block (SpecialTag.encode .array))
      (count : memory.load .int64 block 8 = some (.long size)) (length : words.length = size.toNat)
      (held : WordsAt memory block 2 words) :
      MarkFields memory block words
  | thunk {closure value : List Value} (read : TagAt memory block (SpecialTag.encode .thunk))
      (first : OptionalWord memory block 16 closure) (second : OptionalWord memory block 8 value) :
      MarkFields memory block (closure ++ value)
  | ref {value : List Value} (read : TagAt memory block (SpecialTag.encode .ref))
      (held : OptionalWord memory block 8 value) : MarkFields memory block value
  /-- `lean_task_get` of a finished task (object.cpp:1247-1249) returns its value at once. -/
  | task {value : Value} (read : TagAt memory block (SpecialTag.encode .task))
      (held : memory.load .int64 block 8 = some value) (finished : value ≠ .long 0) :
      MarkFields memory block [value]
  | promise {task : Value} (read : TagAt memory block (SpecialTag.encode .promise))
      (held : memory.load .int64 block 8 = some task) : MarkFields memory block [task]

/-- **The loop of `lean_mark_mt`**, with the entries of its buffer, the last one first. -/
inductive MarkRun : List Value → Memory.State → Memory.State → Prop
  | done {memory : Memory.State} : MarkRun [] memory memory
  | tagged {word : UInt64} {rest : List Value} {memory later : Memory.State} (odd : word % 2 = 1)
      (next : MarkRun rest memory later) : MarkRun (.long word :: rest) memory later
  /-- Persistent and thread-shared: neither positive nor overflowed. -/
  | skip {block : Block} {rc : Int32} {rest : List Value} {memory later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc)
      (shared : rc.toInt ≤ 0 ∧ RcModel.LEAN_RC_STICKY_DROP < rc)
      (next : MarkRun rest memory later) : MarkRun (.pointer block Offset.zero :: rest) memory later
  | mark {block : Block} {rc : Int32} {fields rest : List Value} {memory marked later : Memory.State}
      (count : DecRef.CountAt memory block Offset.zero rc) (single : OneThread rc)
      (store : memory.store .int32 block 0 (.int (markedCount rc).toUInt32) = some marked)
      (held : MarkFields marked block fields)
      (next : MarkRun (fields.reverse ++ rest) marked later) :
      MarkRun (.pointer block Offset.zero :: rest) memory later

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
