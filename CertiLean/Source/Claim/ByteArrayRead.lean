/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.ByteHash
public import CertiLean.Source.Claim.ByteSlice
public import CertiLean.Source.Claim.ScalarArray

import all CertiLean.Source.Extern

/-!
# The reads of a byte array as a table of calls

`ByteArray.size` (`lean_byte_array_size`), `ByteArray.get` (`lean_byte_array_fget`),
`ByteArray.hash` (`lean_byte_array_hash`) and
`ByteArray.validateUTF8` (`lean_string_validate_utf8`) read a byte array object, a scalar array of
one-byte elements (`.scalarArray 1 size capacity bytes`), and keep the state; `ByteArray.decEq`
(`lean_sarray_dec_eq`) and `ByteArray.decidableLT` (`lean_byte_array_dec_lt`) read two byte array
objects, test them, and keep the state. `ByteSlice.beq` compares two slices of such arrays.
`ByteArray.get a i h` takes the array, the index and a
proof `h : i < a.size`; the proof is erased, so the impure arguments are `[.heap a, .tagged i, p]`
with `p` any value, and the C call drops the third one. `ByteArray.uget` takes the same proof
but passes the index as an unboxed machine word (`lean_byte_array_uget`), and `ByteArray.usize`
returns the size as one (`lean_sarray_size`, which reads the size of a float array too).

* `ByteArrayOp`: the operations, with their Lean constants (`ByteArrayOp.name`, injective by
  `ByteArrayOp.name_inj`), C functions (`ByteArrayOp.symbol`) and drop masks
  (`ByteArrayOp.dropped`).
* `ByteArrayOp.name_outside`: no name of the table is in `Source.primNames`, in the `Array`
  table, in the `Nat` table, in the table of the exact quotients or `ByteArray.mk`, so its calls
  are disjoint from those of `Source.Model.Prim`, `ArrayOp.table`, `NatCallOp.table`,
  `ExactOp.table` and `Primitives.withByteArrayCalls`.
  `ByteArrayOp.call_of_withExacts`: so over every primitives `p`, a call of the name of a read with
  the `Array` calls, the `Nat` calls and the exact quotients is a call of `p`.
* `ByteArrayOp.Step`: the source step. `size`: on a byte array object of size `n < 2 ^ 63`, the
  tagged `n`, and `usize` the word `n` when `n < 2 ^ 64`; `get`: on a byte array object and a tagged
  index `i < 2 ^ 63` at which its bytes hold `byte`, the `UInt8` `byte`. `uget` takes a word index.
  `validate` returns whether the bytes are valid UTF-8 as the `UInt8` of a `Bool`.
  `hash` reads all bytes with the runtime seed 11. `decEq` and `decLt` report whether
  the byte arrays are equal (`ByteArray.decEq`), or the first is
  below the second in the lexicographic order (`ByteArray.decidableLT`), as the `UInt8` of the
  `Bool` (`ByteArrayOp.PairStep` at the test). `sliceEq` reads two represented byte ranges
  (`SliceRead.Step`). All keep the state. There is no step on any other
  argument.
* `ByteArrayOp.Step.frame`, `ByteArrayOp.Step.reads`, `ByteArrayOp.Step.unique`: every step keeps
  the invariant, the locals and every object of the state, and it is deterministic.
* `ByteArrayOp.Step.size_allocate`, `ByteArrayOp.Step.usize_allocate`,
  `ByteArrayOp.Step.get_allocate`, `ByteArrayOp.Step.validate_allocate` and `ScanStep.allocate`: the steps exist on the
  object that `ByteArray.mk` allocates (`byteArrayObject`), for a number of bytes that the result
  or the index can hold, the last one for every bytes. `ByteArrayOp.PairStep.allocate`: the step of
  every test of two byte arrays exists on the two objects that two calls of `ByteArray.mk` allocate, for every bytes.
* `ByteArrayOp.all`, `ByteArrayOp.mem_all`: the list of the operations, which holds each.
* `ByteArrayOp.table`: the `CallTable` of the operations.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The reads of a byte array. -/
inductive ByteArrayOp
  /-- `ByteArray.size`, C `lean_byte_array_size`. -/
  | size
  /-- `ByteArray.usize`, C `lean_sarray_size`, the size as an unboxed word. -/
  | usize
  /-- `ByteArray.get`, C `lean_byte_array_fget`. -/
  | get
  /-- `ByteArray.validateUTF8`, C `lean_string_validate_utf8`. -/
  | validate
  /-- `ByteArray.uget`, C `lean_byte_array_uget` on an unboxed index. -/
  | uget
  /-- `ByteArray.decEq`, C `lean_sarray_dec_eq`. -/
  | decEq
  /-- `ByteArray.decidableLT`, C `lean_byte_array_dec_lt`. -/
  | decLt
  /-- `ByteArray.hash`, C `lean_byte_array_hash`. -/
  | hash
  /-- `ByteSlice.beq`, C `lean_byteslice_beq`. -/
  | sliceEq
  deriving DecidableEq

namespace ByteArrayOp

/-- The Lean constant of the operation. -/
def name : ByteArrayOp → Name
  | .size => ``ByteArray.size
  | .usize => ``ByteArray.usize
  | .get => ``ByteArray.get
  | .uget => ``ByteArray.uget
  | .validate => ``ByteArray.validateUTF8
  | .hash => ``ByteArray.hash
  | .decEq => ``ByteArray.decEq
  | .decLt => ``ByteArray.decidableLT
  | .sliceEq => ``ByteSlice.beq

/-- The C function of the operation. -/
def symbol : ByteArrayOp → String
  | .size => "lean_byte_array_size"
  | .usize => "lean_sarray_size"
  | .get => "lean_byte_array_fget"
  | .uget => "lean_byte_array_uget"
  | .validate => "lean_string_validate_utf8"
  | .hash => "lean_byte_array_hash"
  | .decEq => "lean_sarray_dec_eq"
  | .decLt => "lean_byte_array_dec_lt"
  | .sliceEq => "lean_byteslice_beq"

/-- The parameters that the C call drops: for `get` and `uget` the third one, the erased proof that the
index is below the size. -/
def dropped : ByteArrayOp → List Bool
  | .size | .usize => [false]
  | .get | .uget => [false, false, true]
  | .validate | .hash => [false]
  | .decEq | .decLt | .sliceEq => [false, false]

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The name of an operation determines the operation. -/
theorem name_inj {op op' : ByteArrayOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide +kernel)

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- No name of the table is a name of `Source.primNames`, of the `Array` table, of the `Nat`
table, of the table of the exact quotients, or `ByteArray.mk`. -/
theorem name_outside (op : ByteArrayOp) : op.name ∉ primNames ∧
    op.name ∉ ArrayOp.all.map ArrayOp.name ∧ op.name ∉ NatCallOp.all.map NatCallOp.name ∧
    op.name ∉ [ExactOp.nat.name, ExactOp.int.name] ∧ op.name ≠ ``ByteArray.mk := by
  cases op <;> decide +kernel

/-- **No name of the table has a call of the other tables**: over every primitives `p`, a call of
the name `f` of a read (`named`) with the `Array` calls, the `Nat` calls and the exact quotients
is a call of `p` (`ByteArrayOp.name_outside`). -/
theorem call_of_withExacts {p : Primitives} {op : ByteArrayOp} {f : Name} (named : f = op.name)
    {vs : List Value} {s s' : State} {r : Value}
    (call : (p.withArrayCalls.withNatCalls.withTable ExactOp.table).call f vs s s' r) :
    p.call f vs s s' r :=
  CallTable.call_of_withTable (T := ArrayOp.table)
    (fun op' same =>
      (name_outside op).2.1
        ((show op.name = ArrayOp.name op' from (same.trans named).symm) ▸
          List.mem_map_of_mem (ArrayOp.mem_all op')))
    (CallTable.call_of_withTable (T := NatCallOp.table)
      (fun op' same =>
        (name_outside op).2.2.1
          ((show op.name = NatCallOp.name op' from (same.trans named).symm) ▸
            List.mem_map_of_mem (NatCallOp.mem_all op')))
      (CallTable.call_of_withTable (T := ExactOp.table)
        (fun op' same =>
          (name_outside op).2.2.2.1 (by
            rw [show op.name = ExactOp.name op' from (same.trans named).symm]
            cases op' <;> simp))
        call))

/-- A borrowed read of all the bytes produces a scalar and keeps the source state. -/
def ScanStep (read : ByteArray → Scalar) (vs : List Value) (s s' : State) (r : Value) : Prop :=
  ∃ a o n c bytes, vs = [.heap a] ∧ s.heap a = some o ∧ o.payload = .scalarArray 1 n c bytes ∧
    s' = s ∧ r = .scalar (read ⟨bytes.toArray⟩)

/-- Every scan is defined on the object allocated for any byte sequence, including the empty one. -/
theorem ScanStep.allocate (read : ByteArray → Scalar) (s : State) (bytes : List UInt8) :
    ScanStep read [.heap s.next] (s.allocate (byteArrayObject bytes)).1
      (s.allocate (byteArrayObject bytes)).1 (.scalar (read ⟨bytes.toArray⟩)) :=
  ⟨_, _, _, _, _, rfl, State.allocate_lookup s _, rfl, rfl, rfl⟩

/-- The step of a test `test` of two byte arrays from `s` to `s'` with the result `r`: on
`[.heap a, .heap b]` where `a` and `b` hold byte array objects of the bytes `bytes` and `bytes'`,
the `UInt8` of `test` at the byte arrays of `bytes` and `bytes'`, the state kept. -/
def PairStep (test : ByteArray → ByteArray → Bool) (vs : List Value) (s s' : State) (r : Value) :
    Prop :=
  ∃ a o n c bytes b o' n' c' bytes', vs = [.heap a, .heap b] ∧ s.heap a = some o ∧
    o.payload = .scalarArray 1 n c bytes ∧ s.heap b = some o' ∧
    o'.payload = .scalarArray 1 n' c' bytes' ∧ s' = s ∧
    r = .scalar (.uint8 (test (ByteArray.mk bytes.toArray) (ByteArray.mk bytes'.toArray)).toUInt8)

/-- A step of a test of two byte arrays keeps the state. -/
theorem PairStep.same {test : ByteArray → ByteArray → Bool} {vs : List Value} {s s' : State}
    {r : Value} (step : PairStep test vs s s' r) : s' = s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, same, -⟩ := step
  exact same

/-- A step of a test of two byte arrays is deterministic. -/
theorem PairStep.unique {test : ByteArray → ByteArray → Bool} {vs : List Value} {s s₁ s₂ : State}
    {r₁ r₂ : Value} (step₁ : PairStep test vs s s₁ r₁) (step₂ : PairStep test vs s s₂ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  obtain ⟨a, o, n, c, bytes, b, p, m, d, bytes', rfl, found, payload, found', payload', rfl, rfl⟩ :=
    step₁
  obtain ⟨a₂, o₂, n₂, c₂, bytes₂, b₂, p₂, m₂, d₂, bytes₂', same, found₂, payload₂, found₂',
    payload₂', rfl, rfl⟩ := step₂
  obtain ⟨rfl, rfl⟩ : a = a₂ ∧ b = b₂ := by simpa using same
  obtain rfl := Option.some.inj (found.symm.trans found₂)
  obtain rfl := Option.some.inj (found'.symm.trans found₂')
  rw [payload] at payload₂
  rw [payload'] at payload₂'
  cases payload₂
  cases payload₂'
  exact ⟨rfl, rfl⟩

/-- **NON-VACUITY of the step of a test of two byte arrays.** On the two objects that
`ByteArray.mk` allocates for bytes `bytes` and then `bytes'`, every test `test` steps to its
`UInt8` at the two byte arrays, the state kept: so do `ByteArray.decEq` and
`ByteArray.decidableLT`, at every bytes. -/
theorem PairStep.allocate (test : ByteArray → ByteArray → Bool) (s : State)
    (bytes bytes' : List UInt8) :
    PairStep test [.heap s.next, .heap (s.next + 1)]
      ((s.allocate (byteArrayObject bytes)).1.allocate (byteArrayObject bytes')).1
      ((s.allocate (byteArrayObject bytes)).1.allocate (byteArrayObject bytes')).1
      (.scalar
        (.uint8 (test (ByteArray.mk bytes.toArray) (ByteArray.mk bytes'.toArray)).toUInt8)) :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl,
    (State.allocate_preserves_lookup _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _))).trans
      (State.allocate_lookup s _), rfl, State.allocate_lookup _ _, rfl, rfl, rfl⟩

/-- The source step of the operation from `s` to `s'` with the result `r`. `size`: on `[.heap a]`
where `a` holds a byte array object of size `n < 2 ^ 63`, the tagged `n`. `usize`: the same with
the word `n < 2 ^ 64`. `get`: on
`[.heap a, .tagged i, p]` where `a` holds a byte array object whose bytes hold `byte` at
`i < 2 ^ 63` and `p` is any value (the erased proof), the `UInt8` `byte`. `uget` reads the same
element using a word index.
`validate`: on
`[.heap a]` where `a` holds a byte array object, the `UInt8` of `ByteArray.validateUTF8` of its
bytes. `hash` returns the `UInt64` hash of the same bytes, including any zero bytes.
`decEq`, `decLt`: the step of the test of two byte arrays (`PairStep`) whether they are
equal (`ByteArray.decEq`), or the first is below the second (`ByteArray.decidableLT`).
`sliceEq` compares two borrowed slices under `SliceRead.Step`. All keep the
state. -/
def Step : ByteArrayOp → List Value → State → State → Value → Prop
  | .size, vs, s, s', r => ScalarKind.Size .byte .boxed vs s s' r
  | .usize, vs, s, s', r => ScalarKind.Size .byte .word vs s s' r
  | .get, vs, s, s', r => ScalarKind.Get .byte .boxed vs s s' r
  | .uget, vs, s, s', r => ScalarKind.Get .byte .word vs s s' r
  | .validate, vs, s, s', r => ScanStep (fun b => .uint8 b.validateUTF8.toUInt8) vs s s' r
  | .hash, vs, s, s', r =>
      ScanStep (fun b => .uint64 (EmitC.ToClight.stringHashBytes b 11)) vs s s' r
  | .decEq, vs, s, s', r => PairStep (fun x y => decide (x = y)) vs s s' r
  | .decLt, vs, s, s', r => PairStep (fun x y => decide (x < y)) vs s s' r
  | .sliceEq, vs, s, s', r => SliceRead.Step vs s s' r

/-- **Every step keeps the state.** -/
theorem Step.same {op : ByteArrayOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : s' = s := by
  cases op
  · obtain ⟨_, _, _, _, _, -, -, -, -, same, -⟩ := step
    exact same
  · obtain ⟨_, _, _, _, _, -, -, -, -, same, -⟩ := step
    exact same
  · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, same, -⟩ := step
    exact same
  case validate | hash =>
    obtain ⟨_, _, _, _, _, -, -, -, same, -⟩ := step
    exact same
  · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, same, -⟩ := step
    exact same
  · exact PairStep.same (test := fun x y => decide (x = y)) step
  · exact PairStep.same (test := fun x y => decide (x < y)) step
  · obtain ⟨_, _, _, _, -, -, -, same, -⟩ := step
    exact same

/-- **The frame of a step.** From a state with the invariant every step keeps the invariant and
the locals, does not lower `next`, and keeps every object of the state: it keeps the state
(`Step.same`). -/
theorem Step.frame {op : ByteArrayOp} {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (step : op.Step vs s s' r) :
    Inv s' ∧ (∀ x, s'.read x = s.read x) ∧ s.next ≤ s'.next ∧
      ∀ a o, s.heap a = some o → s'.heap a = some o := by
  obtain rfl := step.same
  exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found => found⟩

/-- **A step keeps the locals**, from every state. -/
theorem Step.reads {op : ByteArrayOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x := by
  obtain rfl := step.same
  exact fun _ => rfl

/-- **A step is deterministic.** -/
theorem Step.unique {op : ByteArrayOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (step₁ : op.Step vs s s₁ r₁) (step₂ : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op
  · exact ScalarKind.Size.unique (k := .byte) (form := .boxed) step₁ step₂
  · exact ScalarKind.Size.unique (k := .byte) (form := .word) step₁ step₂
  · exact ScalarKind.Get.unique (k := .byte) (idx := .boxed) step₁ step₂
  case validate | hash =>
    obtain ⟨a, o, n, c, bytes, rfl, found, payload, rfl, rfl⟩ := step₁
    obtain ⟨a', o', n', c', bytes', same, found', payload', rfl, rfl⟩ := step₂
    obtain rfl : a = a' := by simpa using same
    obtain rfl := Option.some.inj (found.symm.trans found')
    rw [payload] at payload'
    cases payload'
    exact ⟨rfl, rfl⟩
  · exact ScalarKind.Get.unique (k := .byte) (idx := .word) step₁ step₂
  · exact PairStep.unique (test := fun x y => decide (x = y)) step₁ step₂
  · exact PairStep.unique (test := fun x y => decide (x < y)) step₁ step₂
  · exact SliceRead.Step.unique step₁ step₂

/-- **NON-VACUITY of the `size` step.** On the object that `ByteArray.mk` allocates for bytes
`bytes` fewer than `2 ^ 63`, `ByteArray.size` steps to their number, the state kept. -/
theorem Step.size_allocate (s : State) {bytes : List UInt8} (small : bytes.length < bound) :
    ByteArrayOp.size.Step [.heap s.next] (s.allocate (byteArrayObject bytes)).1
      (s.allocate (byteArrayObject bytes)).1 (.tagged bytes.length) :=
  ⟨_, _, _, _, _, rfl, State.allocate_lookup s _, rfl, small, rfl, rfl⟩

/-- **NON-VACUITY of the `usize` step.** On the object that `ByteArray.mk` allocates for bytes
`bytes` fewer than `2 ^ 64`, `ByteArray.usize` steps to the word of their number, the state kept. -/
theorem Step.usize_allocate (s : State) {bytes : List UInt8} (small : bytes.length < UInt64.size) :
    ByteArrayOp.usize.Step [.heap s.next] (s.allocate (byteArrayObject bytes)).1
      (s.allocate (byteArrayObject bytes)).1 (.scalar (.usize (UInt64.ofNat bytes.length))) :=
  ⟨_, _, _, _, _, rfl, State.allocate_lookup s _, rfl, small, rfl, rfl⟩

/-- **NON-VACUITY of the `get` step.** On the object that `ByteArray.mk` allocates for bytes
`bytes` fewer than `2 ^ 63`, at every index `i` below their number and every value `p` of the
erased proof, `ByteArray.get` steps to the byte at `i`, the state kept. -/
theorem Step.get_allocate (s : State) {bytes : List UInt8} (small : bytes.length < bound)
    {i : Nat} (inside : i < bytes.length) (p : Value) :
    ByteArrayOp.get.Step [.heap s.next, .tagged i, p] (s.allocate (byteArrayObject bytes)).1
      (s.allocate (byteArrayObject bytes)).1 (.scalar (.uint8 bytes[i])) :=
  ⟨_, _, _, _, _, _, _, _, rfl, State.allocate_lookup s _, rfl, Nat.lt_trans inside small,
    List.getElem?_eq_getElem inside, rfl, rfl⟩

/-- **NON-VACUITY of the `validate` step.** On the object that `ByteArray.mk` allocates for bytes
`bytes`, `ByteArray.validateUTF8` steps to whether they are valid UTF-8, the state kept. -/
theorem Step.validate_allocate (s : State) (bytes : List UInt8) :
    ByteArrayOp.validate.Step [.heap s.next] (s.allocate (byteArrayObject bytes)).1
      (s.allocate (byteArrayObject bytes)).1
      (.scalar (.uint8 (ByteArray.mk bytes.toArray).validateUTF8.toUInt8)) :=
  ScanStep.allocate (fun b => .uint8 b.validateUTF8.toUInt8) s bytes

end ByteArrayOp

/-- Every read of a byte array, in the order of the constructors. -/
def ByteArrayOp.all : List ByteArrayOp :=
  [.size, .usize, .get, .validate, .uget, .decEq, .decLt, .hash, .sliceEq]

/-- Every read is in `ByteArrayOp.all`. -/
theorem ByteArrayOp.mem_all (op : ByteArrayOp) : op ∈ ByteArrayOp.all := by
  cases op <;> simp [ByteArrayOp.all]

/-- The table of the reads of a byte array. -/
def ByteArrayOp.table : CallTable ByteArrayOp :=
  ⟨ByteArrayOp.name, ByteArrayOp.symbol, ByteArrayOp.dropped, ByteArrayOp.Step,
    ByteArrayOp.name_inj⟩

end CertiLean.Source.Model
