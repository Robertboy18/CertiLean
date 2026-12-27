/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.ArrayRelease
public import CertiLean.Source.Claim.ByteWrite

/-!
# Copy-on-write for byte arrays

The two writes share a capacity check and the same allocation, copy and release.
The runtime reuses an exclusive buffer with enough room. Otherwise it copies into
a fresh exclusive buffer, releases the old one and executes the in-place write.
A source offset past the end bypasses all three memory operations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (ByteWriteOp)
open CertiLean.Source.Model.ByteWriteOp (Edit)
open CertiLean.Source.Claim (byteArrayRep arrayDataOffset)
open CertiLean.Runtime.RcModel (decRef)

/-- The scalar-array payload of a live block. -/
def Readable (m : Memory.State) (b : Block) (xs : List UInt8) : Prop :=
  m.validBlock b ∧ byteArrayRep.holds m xs (.pointer b Offset.zero)

/-- The arguments of the runtime write with the specified destination pointer. -/
def values (dst : Block) : Edit Block → List Value
  | .push x => [.pointer dst Offset.zero, .int x.toUInt32]
  | .slice src _ i j n p => ByteSlice.args src i dst j n p

/-- Both writes ultimately use their ordinary in-place rules. -/
def stores (e : Edit Block) (dst : Block) (m : Memory.State) (v : Value)
    (out : Memory.State) : Prop :=
  match e with
  | .push x => ByteArrayPushInPlace (values dst (.push x)) m v out
  | .slice src xs i j n p => ByteSlice.InPlace (values dst (.slice src xs i j n p)) m v out

/-- The three branches of the runtime. A copy requests only a representable capacity.
Its old buffer may also be the source if the decrement leaves that buffer live. -/
inductive Action (e : Edit Block) (m : Memory.State) (dst : Block)
    (ys : List UInt8) (c : Nat) (r : Int32) : Value → Memory.State → Prop
  | skip (past : e.skip = true) : Action e m dst ys c r (.pointer dst Offset.zero) m
  | reuse {v out} (active : e.skip = false) (apart : e.Safe dst False) (one : r = 1)
      (room : (e.result ys).length ≤ c) (written : stores e dst m v out) :
      Action e m dst ys c r v out
  | move {copied ready v out} (active : e.skip = false)
      (safe : e.Safe dst (decRef r ≠ none)) (need : r ≠ 1 ∨ c < (e.result ys).length)
      (allocated : CertiLean.EndToEnd.Replay.ByteBuffer.build m (e.capacity c ys) ys = some copied)
      (released : DecRefRuntimeLayer.Release copied dst ready)
      (written : stores e m.nextBlock ready v out) :
      Action e m dst ys c r v out

/-- The call starts with a represented destination and, for a slice, a represented source.
Its postcondition is the concrete allocation and store sequence. -/
def Call (op : ByteWriteOp) (args : List Value) (m : Memory.State) (v : Value)
    (out : Memory.State) : Prop :=
  ∃ (e : Edit Block) (b : Block) (ys : List UInt8) (c : Nat) (r : Int32),
    op = e.op ∧ args = values b e ∧ Readable m b ys ∧ ys.length ≤ c ∧ Buffer m b c r ∧
    e.Reads (Readable m) ∧ Action e m b ys c r v out

variable {e : Edit Block} {m out copied ready : Memory.State} {b : Block}
  {c : Nat} {r : Int32} {ys : List UInt8}

/-- The C loops never shrink the live prefix. This is also true of clipped slices. -/
theorem fits_old (e : Edit Block) (ys : List UInt8) : ys.length ≤ (e.result ys).length := by
  cases e with
  | push => simp [Edit.result]
  | slice src xs i j n p =>
    change ys.length ≤ (Edit.sliceBytes xs ys i j n p).length
    rw [Edit.slice_length]
    exact Nat.le_max_left _ _

/-- Every write to a prepared destination satisfies its in-place contract and
leaves the bytes of the Lean operation while preserving the header and other blocks. -/
theorem write (held : byteArrayRep.holds m ys (.pointer b Offset.zero))
    (reads : e.Reads (Readable m)) (apart : e.Safe b False)
    (buf : Buffer m b c 1) (room : (e.result ys).length ≤ c) :
    ∃ out, stores e b m (.pointer b Offset.zero) out ∧
      byteArrayRep.holds out (e.result ys) (.pointer b Offset.zero) ∧ Frame m out b := by
  have target := buf.exclusive
  cases e with
  | push x =>
    have spare : ys.length < c := by simpa [Edit.result, Nat.lt_iff_add_one_le] using room
    obtain ⟨_, out, _, call⟩ := byteArrayPush_model (b := x) held target.capacity spare
      target.fits target.exclusive (target.byte spare) target.size
    obtain ⟨rfl, result⟩ := call.result_rep held
    refine ⟨out, call, result, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, stored, same⟩ := call
    obtain ⟨rfl, _⟩ := Value.pointer.inj same
    exact push_frame stored
  | slice src xs i j n p =>
    obtain ⟨⟨_, sx⟩, si, sj, sn⟩ := reads
    obtain ⟨out, _, call⟩ := ByteSlice.model (precise := p) sx held
      (apart.resolve_right id) si sj sn target room
    exact ⟨out, call, (call.result_rep sx held si sj sn).2⟩

/-- A slice retains its source across a move. When the source equals the old destination,
both views have the same bytes and the old reference count must survive. -/
private theorem movedSource (dst : Readable m b ys) (reads : e.Reads (Readable m))
    (safe : e.Safe b (decRef r ≠ none)) (made : Fresh m copied (e.capacity c ys) ys)
    (dropped : Dropped copied ready b c r ys) :
    e.Reads (Readable ready) ∧ e.Safe m.nextBlock False := by
  cases e with
  | push => exact ⟨trivial, trivial⟩
  | slice src xs i j n p =>
    obtain ⟨⟨valid, sx⟩, si, sj, sn⟩ := reads
    have live : ready.validBlock src := by
      unfold Memory.State.validBlock
      rw [dropped.frontier]
      exact made.old.validBlock valid
    have distinct : src ≠ m.nextBlock := by
      rintro rfl
      simp [Memory.State.validBlock] at valid
    refine ⟨⟨⟨live, ?_⟩, si, sj, sn⟩, .inl distinct⟩
    by_cases eq : src = b
    · subst src
      obtain rfl := byteArrayRep.functional _ _ _ _ sx dst.2
      obtain ⟨word, kept⟩ := Option.ne_none_iff_exists'.mp (safe.resolve_left (by simp))
      exact (dropped.survives word kept).2
    exact Source.Model.ScalarKind.holds_agrees (k := .byte) sx
      ((made.old.agrees _ valid).trans (dropped.agrees _ eq))

/-- Every permitted copy and growth policy produces an exclusive fresh buffer containing
the result, even when the source and destination are shared views of the same array. -/
theorem move (dst : Readable m b ys) (buf : Buffer m b c r) (reads : e.Reads (Readable m))
    (safe : e.Safe b (decRef r ≠ none)) (fits : arrayDataOffset + e.capacity c ys < UInt64.size) :
    ∃ copied ready out,
      Fresh m copied (e.capacity c ys) ys ∧ Dropped copied ready b c r ys ∧
      stores e m.nextBlock ready (.pointer m.nextBlock Offset.zero) out ∧
      byteArrayRep.holds out (e.result ys) (.pointer m.nextBlock Offset.zero) ∧
      Buffer out m.nextBlock (e.capacity c ys) 1 ∧ Frame ready out m.nextBlock := by
  obtain ⟨copied, made⟩ := reserve m (Nat.le_trans (fits_old e ys) (e.room c ys)) fits
  have same := made.old.agrees _ dst.1
  obtain ⟨ready, dropped⟩ := drop (buf.agrees same)
    (Source.Model.ScalarKind.holds_agrees (k := .byte) dst.2 same)
  have fresh : m.nextBlock ≠ b := by
    rintro rfl
    exact (by simp [Memory.State.validBlock] : ¬m.validBlock m.nextBlock) dst.1
  have keep := dropped.agrees _ fresh
  obtain ⟨reads', apart⟩ := movedSource dst reads safe made dropped
  obtain ⟨out, written, result, frame⟩ := write
    (Source.Model.ScalarKind.holds_agrees (k := .byte) made.bytes keep)
    reads' apart (made.buffer.agrees keep) (e.room c ys)
  exact ⟨copied, ready, out, made, dropped, written, result,
    frame.buffer (made.buffer.agrees keep), frame⟩

/-- Every write on a represented, safely borrowed buffer with representable capacity
has a concrete result. Its initialized bytes are exactly the Lean push or slice. -/
theorem model (dst : Readable m b ys) (oldRoom : ys.length ≤ c) (buf : Buffer m b c r)
    (reads : e.Reads (Readable m)) (safe : e.skip = false → e.Safe b (decRef r ≠ none))
    (fits : arrayDataOffset + e.capacity c ys < UInt64.size) :
    ∃ block out, Call e.op (values b e) m (.pointer block Offset.zero) out ∧
      byteArrayRep.holds out (e.result ys) (.pointer block Offset.zero) := by
  have call {v out} (act : Action e m b ys c r v out) : Call e.op (values b e) m v out :=
    ⟨e, b, ys, c, r, rfl, rfl, dst, oldRoom, buf, reads, act⟩
  rcases Edit.choose (exclusive := r = 1) (e.result ys).length c
      (by rintro rfl h; exact h CertiLean.Runtime.RcModel.decRef_one) safe with
    past | ⟨active, ⟨apart, one, room⟩ | ⟨ok, need⟩⟩
  · exact ⟨b, m, call (.skip past), by rw [Edit.skipped past]; exact dst.2⟩
  · obtain ⟨out, stored, held, _⟩ := write dst.2 reads apart (one ▸ buf) room
    exact ⟨b, out, call (.reuse active apart one room stored), held⟩
  · obtain ⟨_, _, out, made, dropped, stored, held, _, _⟩ := move dst buf reads ok fits
    exact ⟨_, out, call (.move active ok need made.build dropped.release stored), held⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ByteWrite

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.EmitC

/-- Push can update an exclusive buffer or allocate and copy. The registered rule
is also the one that the certified call uses. -/
def byteArrayPushEntry : Entry where
  spec :=
    let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    ⟨"lean_byte_array_push", [obj, ScalarClight.uint8Type], obj⟩
  rule _ := ByteWrite.Call .push

attribute [contract_row "lean_byte_array_push" ByteWrite.model ByteArray.push] byteArrayPushEntry

/-- Five object arguments and a one-byte exact-capacity flag, returning an object.
The rule includes skipped copies, reuse, growth and copy-on-write. -/
def byteArrayCopySliceEntry : Entry where
  spec :=
    let obj := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    ⟨"lean_byte_array_copy_slice", [obj, obj, obj, obj, obj, ScalarClight.uint8Type], obj⟩
  rule _ := ByteWrite.Call .copySlice

attribute [contract_row "lean_byte_array_copy_slice" ByteWrite.model ByteArray.copySlice]
  byteArrayCopySliceEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
