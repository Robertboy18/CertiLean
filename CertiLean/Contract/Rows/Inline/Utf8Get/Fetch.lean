/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Range

/-!
# Reading continuation bytes

Each alternative first checks its last byte against the UTF-8 byte
count. All addresses and additions used by that alternative are
therefore in range, with no need for a separate bound on continuation
positions. Even the last byte lies strictly before the trailing NUL.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open Utf8Position
open ObjectBody (t2 t3 t4 t5 t6 t7 t8)
open ByteArray.utf8DecodeChar?

/-- The index, size, data pointer, and leading byte after the common
prefix. The leading byte has already been converted to unsigned. -/
structure AtByte {p : CheckedProgram} {rt : Runtime.Interface}
    (m : Memory.State) (block : Block) (s : _root_.String) (n : Nat)
    (t : TempEnvironment (clightModel p rt)) : Prop where
  live : m.validBlock block
  holds : stringObjectRep.holds m s (.pointer block Offset.zero)
  inside : n < s.toByteArray.size
  idx : t t2 = some (.long (UInt64.ofNat n))
  length : t t3 = some (.long (UInt64.ofNat s.utf8ByteSize))
  addr : t t4 = some (.pointer block (Offset.ofInt 32))
  first : t t5 = some (.int s.toByteArray[n].toUInt32)

namespace AtByte

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader}
    {mode : Mode} {pending : List Statement} {block : Block} {s : _root_.String}
    {n j : Nat} {r : UInt32}

/-- The test `i+j < size` succeeds before any continuation-byte loads. -/
theorem bounded_runs (buf : AtByte m block s n t) (last : n + j < s.toByteArray.size)
    (low : 1 ≤ j) (high : j ≤ 3) {body : Statement}
    (cont : BodyUpdates p rt mode.code.function m (.int r) body pending m v t) :
    BodyUpdates p rt mode.code.function m (.int r) (bounded j body) pending m v t := by
  have within : n + j < s.utf8ByteSize := last
  have endFits := (ObjectBody.size_load buf.holds).2
  refine .ifThenElse true (.binary (v := .int 1) (Advance.add buf.idx low (by omega))
    (.temporary buf.length) ?_) (fun _ => rfl) cont
  intro mem
  have check := ObjectBody.less_words (program := p) (runtime := rt) (i := n + j)
    (n := s.utf8ByteSize) (by omega) (by omega) mem
  rw [decide_eq_true within] at check
  exact check

/-- Read one further byte, with the two explicit unsigned conversions. -/
theorem more {u : TempEnvironment (clightModel p rt)}
    (buf : AtByte m block s n t) (last : n + j < s.toByteArray.size) (low : 1 ≤ j) (high : j ≤ 3)
    (idx : u t2 = t t2) (addr : u t4 = t t4) :
    HasValue p rt m v u (byte j) (.int s.toByteArray[n + j].toUInt32) :=
  .cast (u := .int s.toByteArray[n + j].toUInt32)
    (.cast (ObjectBody.char_value (e := data) (i := Advance.amount j)
      (.temporary (addr.trans buf.addr)) (Advance.add (idx.trans buf.idx) low (by omega))
      rfl buf.live buf.holds last) (ObjectBody.char_casts _)) (fun _ => rfl)

/-- One continuation. -/
theorem two (buf : AtByte m block s n t) (last : n + 1 < s.toByteArray.size)
    (low : 0x80 ≤ assemble₂Unchecked s.toByteArray[n] s.toByteArray[n + 1]) :
    BodyUpdates p rt mode.code.function m
      (.int (assemble₂Unchecked s.toByteArray[n] s.toByteArray[n + 1]))
      (bounded 1 (fetch t6 1 result₂)) pending m v t := by
  refine buf.bounded_runs last (by decide) (by decide) <|
    .sequence <| .setTemp (buf.more (u := t) last (by decide) (by decide) rfl rfl) <|
    .next ?_
  exact pair_runs (t := t.set t6 (.int s.toByteArray[n + 1].toUInt32)) buf.first rfl low

/-- Two continuations. -/
theorem three (buf : AtByte m block s n t) (last : n + 2 < s.toByteArray.size)
    (low : 0x800 ≤ assemble₃Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2])
    (scalar : assemble₃Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2] < 0xd800 ∨
      0xdfff < assemble₃Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2]) :
    BodyUpdates p rt mode.code.function m
      (.int (assemble₃Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2]))
      (bounded 2 (fetch t6 1 (fetch t7 2 result₃))) pending m v t := by
  let u := t.set t6 (.int s.toByteArray[n + 1].toUInt32)
  let w := u.set t7 (.int s.toByteArray[n + 2].toUInt32)
  refine buf.bounded_runs last (by decide) (by decide) <|
    .sequence <| .setTemp (buf.more (u := t) (j := 1) (by omega) (by decide) (by decide) rfl rfl) <|
    .next <| .sequence <| .setTemp (buf.more (u := u) last (by decide) (by decide) rfl rfl) <|
    .next ?_
  exact triple_runs (t := w) buf.first rfl rfl low scalar

/-- Three continuations. -/
theorem four (buf : AtByte m block s n t) (last : n + 3 < s.toByteArray.size)
    (low : 0x10000 ≤ assemble₄Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2]
      s.toByteArray[n + 3])
    (high : assemble₄Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2]
      s.toByteArray[n + 3] ≤ 0x10ffff) :
    BodyUpdates p rt mode.code.function m
      (.int (assemble₄Unchecked s.toByteArray[n] s.toByteArray[n + 1] s.toByteArray[n + 2]
        s.toByteArray[n + 3]))
      (bounded 3 (fetch t6 1 (fetch t7 2 (fetch t8 3 result₄)))) pending m v t := by
  let u := t.set t6 (.int s.toByteArray[n + 1].toUInt32)
  let w := u.set t7 (.int s.toByteArray[n + 2].toUInt32)
  let x := w.set t8 (.int s.toByteArray[n + 3].toUInt32)
  refine buf.bounded_runs last (by decide) (by decide) <|
    .sequence <| .setTemp (buf.more (u := t) (j := 1) (by omega) (by decide) (by decide) rfl rfl) <|
    .next <| .sequence <|
    .setTemp (buf.more (u := u) (j := 2) (by omega) (by decide) (by decide) rfl rfl) <|
    .next <| .sequence <| .setTemp (buf.more (u := w) last (by decide) (by decide) rfl rfl) <|
    .next ?_
  exact quad_runs (t := x) buf.first rfl rfl rfl low high

end AtByte

end CertiLean.Tactic.Header.Inline.Utf8Get
