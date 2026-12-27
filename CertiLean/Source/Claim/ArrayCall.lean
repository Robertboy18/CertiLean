/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.CallTable

import all CertiLean.Source.Extern

/-!
# `Array` values and the source steps of the `Array` externs

The source model `Source.Model.prims` has no `Array` value and no step for an `Array` extern.
This module adds both without editing it, in the namespace of the model:

* `ObjectRep P`: the pattern of a representation by one heap object, a heap value whose payload
  `P` relates to the represented value. `ArrayPayload E` is the `.array` payload of a list whose
  elements represent its entries by `E`, so `ArrayRep E = ObjectRep (ArrayPayload E)` is general
  in the element representation; `Same`, the value itself, is the element relation of a
  polymorphic array. A string is the same pattern over the `.string` payload.
* `ArrayOp`: the table of the `Array` externs of this module, `Array.mkEmpty` and
  `Array.emptyWithCapacity` (both `lean_mk_empty_array_with_capacity`, lean.h:1094-1097),
  `Array.push` (`lean_array_push`, lean.h:1226) and `Array.size` (`lean_array_get_size`,
  lean.h:1086-1088), and the string externs `String.utf8ByteSize`
  (`lean_string_utf8_byte_size`, lean.h:1559), `String.decEq` (`lean_string_dec_eq`,
  lean.h:1567), `String.Pos.Raw.get` (`lean_string_utf8_get`, lean.h:1525) and `String.extract`
  (`lean_string_utf8_extract_fast`), with the source step of each (`ArrayOp.Step`) on the impure
  arguments, the erased type argument of an `Array` extern first (`ArrayOp.dropped` marks the
  arguments that the C call drops):
  * the empty arrays: on a tagged capacity `c` whose object size `24 + 8 * c` fits in 64 bits
    (`CapacityFits`, the checked arithmetic of `lean_alloc_array`, lean.h:1033-1039), one fresh
    array object of capacity `c` and no element (`arrayObject`);
  * `Array.push` on an exclusive array (single-threaded count one) with a free slot
    (`size < capacity`) and an object value `v`: the object itself, its payload replaced by the
    elements followed by `v`, the branch of `lean_array_push` that writes in place. A push on a
    shared or full array (which copies or expands the array in the C runtime) has no step, so a
    claim over source runs says nothing about such a push;
  * `Array.size` on an array object of size `n < 2 ^ 63`: the tagged `n`, the state kept.
  * `String.utf8ByteSize` on a string object of size `size` (the bytes and the terminator)
    with `size - 1 < 2 ^ 63`: the tagged `size - 1`, the state kept;
  * `String.decEq` on two string objects: the `UInt8` 1 when their bytes are equal and 0
    otherwise, the state kept;
  * `String.Pos.Raw.get` on a string object of a string `text` (its bytes are
    `stringRuntimeBytes text`, which determine `text`: `stringRuntimeBytes_inj`) and a tagged
    position `n < 2 ^ 63` that is a valid position of `text` or at least its UTF-8 size: the
    `UInt32` code point of `String.Pos.Raw.get text ⟨n⟩`, the state kept. A position inside a
    character has no step;
  * `String.Pos.Raw.next` (`lean_string_utf8_next`) on the arguments of `String.Pos.Raw.get`:
    the tagged next position `(String.Pos.Raw.next text ⟨n⟩).byteIdx` when it is below `2 ^ 63`
    (then `n` is too), the state kept. A position inside a character has no step;
  * `String.Pos.Raw.prev` (`lean_string_utf8_prev`) on the arguments of `String.Pos.Raw.get`:
    the tagged position `(String.Pos.Raw.prev text ⟨n⟩).byteIdx` before `n`, the state kept. A
    position inside a character has no step;
  * `String.extract` on a string object of a string `text` and two tagged byte indices `b`,
    `e < 2 ^ 63` of positions `start`, `stop` of `text`: one fresh string object of
    `text.extract start stop` (`HeapObject.initialString`);
  * `String.Pos.Raw.extract` (`lean_string_utf8_extract`, lean.h:1558) on raw byte indices:
    the step of `String.extract`, so only at the byte indices of two positions, where the two
    functions agree (`ArrayOp.rawExtract_eq_extract`). Raw indices inside a character have no
    step;
  * `Array.replicate` (`lean_mk_array`, lean.h:1227) on a tagged size `n` with `CapacityFits n`
    and an object element `v`: one fresh array object of capacity `n` holding `n` copies of `v`,
    then the count of a heap `v` incremented by `n - 1` (`Increment`; the argument's own
    reference is the `n`-th). A heap element at `n = 0` (which the C function releases) or at
    `n - 1` above `LEAN_RC_INC_MAX` has no step;
  * `String.getUTF8Byte` (`lean_string_get_byte_fast`, lean.h:1534) and `String.decodeChar`
    (`lean_string_utf8_get_fast`, lean.h:1527) on a string object of a string `text`, a tagged
    position `n < 2 ^ 63` before the end, respectively where a character is decoded, and the
    erased proof: the `UInt8` byte, respectively the `UInt32` code point there, the state kept;
  * `Array.get!InternalBorrowed` (`lean_array_get_borrowed`, lean.h:1133) on a default value,
    an array object and a tagged index below its size whose element is an object value: the
    element, the state kept;
  * `Array.get!Internal` (`lean_array_get`, lean.h:1118) on the same arguments: the element, its
    count incremented by one (`Increment`). An index out of bounds, at which the C function
    increments the default value and panics, has no step;
  * `String.Pos.next` (`lean_string_utf8_next_fast`, lean.h:1545) on a string object of a string
    `text`, the tagged byte index of a position `pos` other than the end and the erased proof
    `ne`: the tagged byte index of `pos.next ne` when it is below `2 ^ 63`, the state kept;
  * `String.length` (`lean_string_length`, lean.h:1523) on a string object of a string `text`
    with `text.length < 2 ^ 63`: the tagged `text.length`, the state kept;
  * `String.Pos.Raw.atEnd` (`lean_string_utf8_at_end`, lean.h:1555) on a string object of a
    string `text` and a tagged position `n < 2 ^ 63`: the `UInt8` of
    `String.Pos.Raw.atEnd text ⟨n⟩`, the state kept;
  * `String.Pos.Raw.next'` (`lean_string_utf8_next_fast`, the C function of `String.Pos.next`) on
    a string object of a string `text`, a tagged valid position `n` of `text` before its end and
    the erased proof: the tagged byte index of `String.Pos.Raw.next' text ⟨n⟩ _` when it is below
    `2 ^ 63`, the state kept. A position inside a character has no step;
  * `Array.pop` (`lean_array_pop`, lean.h:1192) on an exclusive array (single-threaded count one)
    that is empty or whose last element is a tagged scalar: the object itself, its payload
    replaced by the elements without the last one, the branch of `lean_array_pop` that lowers the
    size in place and releases nothing. A pop on a shared array or of a heap element (which the C
    runtime copies, respectively releases) has no step;
  * `Array.swap` (`lean_array_fswap`, lean.h:1213) on an exclusive array (single-threaded count
    one) and two tagged indices below its size: the object itself, its payload replaced by the
    elements with the two entries exchanged, the branch of `lean_array_fswap` that exchanges the
    two slots in place and changes no count. A swap on a shared array (which the C runtime
    copies) has no step;
  * `String.Pos.Raw.get'` (`lean_string_utf8_get_fast`, the C function of `String.decodeChar`) on
    a string object of a string `text`, a tagged valid position `n < 2 ^ 63` of `text` before its
    end and the erased proof: the `UInt32` code point of `String.Pos.Raw.get' text ⟨n⟩ _`, the
    state kept. A position inside a character has no step;
  * `Array.swapIfInBounds` (`lean_array_swap`, lean.h:1217) on an array and two tagged indices:
    the object itself, on an exclusive array with both indices below its size its payload
    replaced as by `Array.swap`, and with an index at or above its size the state kept. A swap in
    bounds of a shared array (which the C runtime copies) has no step;
  * `String.Slice.Pattern.Internal.memcmpStr`, `memcmpStrLt` and `memcmpStrCompare`
    (`lean_string_memcmp`, `lean_string_memcmp_lt`, `lean_string_memcmp_compare`, lean.h:1571-1573,
    runtime C) on two string objects of strings `text` and `text'`, tagged positions `i`, `j` and a
    tagged length `n` below `2 ^ 63` whose slices fit in the strings, and the two erased proofs:
    the `UInt8` of the `Bool`, respectively of the `Ordering`, of
    `memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n` (`ArrayOp.memcmpCode`), the state kept;
  * `String.Internal.length`, `String.Internal.get`, `String.Internal.next`,
    `String.Internal.atEnd`, `String.Internal.getUTF8Byte` and `String.Internal.extract`, the
    opaque externs of `Init.Data.String.Bootstrap` with the C functions of `String.length`,
    `String.Pos.Raw.get`, `String.Pos.Raw.next`, `String.Pos.Raw.atEnd`, `String.getUTF8Byte` and
    `String.Pos.Raw.extract`: the step of the function with the same C function, since the step
    describes the C call.
* `ArrayOp.table`: the table as a `CallTable`, and `Primitives.withArrayCalls p`: the primitives
  `p` with its calls added (`Primitives.withTable`). At `Source.Model.prims` a call of a name of
  the table is exactly its step (`call_withArrayCalls_prims`), since no name of the table is in
  `Source.primNames` (`ArrayOp.names_facts`), and a name outside both tables has no call
  (`not_call_withArrayCalls_prims`).
* `ArrayOp.Step.frame`, `ArrayOp.Step.reads`, `ArrayOp.Step.wellFormed`, `ArrayOp.Step.unique`:
  every step keeps the invariant, the locals, every object other than its result and its arguments
  and the validity of every object, and is deterministic.
* `ArrayOp.empty_rep`, `ArrayOp.push_rep`, `ArrayOp.size_rep`: the meaning of the steps on
  represented arrays, for every element representation `E` that the step keeps;
  `ArrayOp.size_exists`: the size step exists on every array below `2 ^ 63` entries.
* `ArrayOp.element_exists`, `ArrayOp.getBorrowed_exists`, `ArrayOp.ugetBorrowed_exists`: the
  borrowed reads of an element by a boxed index (`Array.getInternalBorrowed`) and by a `USize`
  index (`Array.ugetBorrowed`, `lean_array_uget_borrowed`, lean.h:1104) exist on every array
  object of a valid state at every index below its size.
* `ArrayOp.set_exists`, `ArrayOp.uset_exists`: the in-place writes over a scalar element by a
  boxed index (`Array.set`) and by a `USize` index (`Array.uset`, `lean_array_uset`, lean.h:1169)
  exist on every exclusive array object of a valid state.
* `ArrayOp.swap_exists`: the in-place exchange of two elements (`Array.swap`) exists on every
  exclusive array object of a valid state at every two indices below its size;
  `ArrayOp.swapIfInBounds_exists`: the step of `Array.swapIfInBounds` exists on every array object
  of a valid state at every two indices, when both are below its size on an exclusive one.
* `Pushes`, `literal_exists`: the steps of an array literal `#[x₁, …, xₙ]` as the compiler emits
  it (`Array.mkEmpty n`, then one `Array.push` per element; the same with
  `Array.emptyWithCapacity n`): from every state with the invariant, for every list of object
  values whose object size fits, the steps exist and their result represents the list. This
  covers every literal length.

* `closedCall_withArrayCalls`: a closed call over `p` is one over `p.withArrayCalls`. A closed
  call over `p.withArrayCalls` of the name of an operation that has no call in `p` is a step of the
  operation by `CallTable.step_of_closedCall`, as for every table.

Proof scope: none by itself. These are the source half of the route for the `Array` externs
(the constructor `arrayCall` of `CalleeBodyReadyWith`).
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-! ## Representations by one heap object -/

/-- `v` is a heap object of `s` whose payload `P s` relates to `x`. -/
def ObjectRep {α : Type} (P : State → Payload → α → Prop) (s : State) (x : α) (v : Value) :
    Prop :=
  ∃ a o, v = .heap a ∧ s.heap a = some o ∧ P s o.payload x

/-- The `.array` payload of the list `xs`: its size and its number of elements are the length of
`xs`, and its `i`-th element represents the `i`-th entry of `xs` by `E`. The capacity is free. -/
def ArrayPayload {α : Type} (E : State → α → Value → Prop) (s : State) (payload : Payload)
    (xs : List α) : Prop :=
  ∃ capacity elements, payload = .array xs.length capacity elements ∧
    elements.length = xs.length ∧
    ∀ i (hx : i < xs.length) (he : i < elements.length), E s xs[i] elements[i]

/-- `v` represents `xs` at `s` by an array object whose elements represent the entries of `xs`
by `E`. -/
abbrev ArrayRep {α : Type} (E : State → α → Value → Prop) : State → List α → Value → Prop :=
  ObjectRep (ArrayPayload E)

/-- The element relation of a polymorphic array: the element value itself. -/
def Same (_ : State) (x v : Value) : Prop := v = x

/-- An array of `Same` holds exactly its list: `v` represents `xs` when it is a heap object whose
payload is `.array xs.length capacity xs` for some capacity. -/
theorem arrayRep_same_iff {s : State} {xs : List Value} {v : Value} :
    ArrayRep Same s xs v ↔
      ∃ a o capacity, v = .heap a ∧ s.heap a = some o ∧ o.payload = .array xs.length capacity xs := by
  constructor
  · rintro ⟨a, o, rfl, found, capacity, elements, payload, length, all⟩
    obtain rfl : elements = xs := List.ext_getElem length fun i he hx => all i hx he
    exact ⟨a, o, capacity, rfl, found, payload⟩
  · rintro ⟨a, o, capacity, rfl, found, payload⟩
    exact ⟨a, o, rfl, found, capacity, xs, payload, rfl, fun _ _ _ => rfl⟩

/-- A representation by `E` determines its list when `E` determines its entries. -/
theorem ArrayRep.unique {α : Type} {E : State → α → Value → Prop}
    (unique : ∀ {s x y v}, E s x v → E s y v → x = y) {s : State} {xs ys : List α} {v : Value}
    (h : ArrayRep E s xs v) (h' : ArrayRep E s ys v) : xs = ys := by
  obtain ⟨a, o, rfl, found, c, elements, payload, length, all⟩ := h
  obtain ⟨a', o', same, found', c', elements', payload', length', all'⟩ := h'
  cases same
  rw [found] at found'
  cases found'
  rw [payload] at payload'
  obtain ⟨sizes, -, rfl⟩ := Payload.array.inj payload'
  exact List.ext_getElem sizes fun i hx hy => unique (all i hx (by omega)) (all' i hy (by omega))

/-! ## The table of the `Array` externs -/

/-- The `Array` externs with a source step. -/
inductive ArrayOp
  | mkEmpty
  | emptyWithCapacity
  | push
  | size
  | utf8ByteSize
  | decEq
  | utf8Get
  | extract
  | rawExtract
  | getBorrowed
  | set
  | usize
  | ugetBorrowed
  | uset
  | getInternal
  | uget
  | utf8Next
  | utf8Prev
  | replicate
  | utf8Byte
  | decodeChar
  | getBangBorrowed
  | getBang
  | posNext
  | atEnd
  | length
  | rawNextFast
  | pop
  | swap
  | rawGetFast
  | thunkGet
  | swapIfInBounds
  | memcmp
  | memcmpLt
  | memcmpCompare
  | internalLength
  | internalGet
  | internalNext
  | internalAtEnd
  | internalByte
  | internalExtract
  deriving DecidableEq, Repr

namespace ArrayOp

/-- Every operation of the table. -/
def all : List ArrayOp := [.mkEmpty, .emptyWithCapacity, .push, .size, .utf8ByteSize, .decEq,
  .utf8Get, .extract, .rawExtract, .getBorrowed, .set, .usize, .ugetBorrowed,
  .uset, .getInternal, .uget, .utf8Next, .utf8Prev, .replicate, .utf8Byte, .decodeChar,
  .getBangBorrowed, .getBang, .posNext, .atEnd, .length, .rawNextFast, .pop, .swap, .rawGetFast,
  .thunkGet, .swapIfInBounds, .memcmp, .memcmpLt, .memcmpCompare, .internalLength, .internalGet,
  .internalNext, .internalAtEnd, .internalByte, .internalExtract]

/-- Every operation is in `all`. -/
theorem mem_all (op : ArrayOp) : op ∈ all := by
  cases op <;> simp [all]

/-- The Lean constant of each operation. -/
def name : ArrayOp → Name
  | .mkEmpty => ``Array.mkEmpty
  | .emptyWithCapacity => ``Array.emptyWithCapacity
  | .push => ``Array.push
  | .size => ``Array.size
  | .utf8ByteSize => ``String.utf8ByteSize
  | .decEq => ``String.decEq
  | .utf8Get => ``String.Pos.Raw.get
  | .extract => ``String.extract
  | .rawExtract => ``String.Pos.Raw.extract
  | .getBorrowed => ``Array.getInternalBorrowed
  | .set => ``Array.set
  | .usize => ``Array.usize
  | .ugetBorrowed => ``Array.ugetBorrowed
  | .uset => ``Array.uset
  | .getInternal => ``Array.getInternal
  | .uget => ``Array.uget
  | .utf8Next => ``String.Pos.Raw.next
  | .utf8Prev => ``String.Pos.Raw.prev
  | .replicate => ``Array.replicate
  | .utf8Byte => ``String.getUTF8Byte
  | .decodeChar => ``String.decodeChar
  | .getBangBorrowed => ``Array.get!InternalBorrowed
  | .getBang => ``Array.get!Internal
  | .posNext => ``String.Pos.next
  | .atEnd => ``String.Pos.Raw.atEnd
  | .length => ``String.length
  | .rawNextFast => ``String.Pos.Raw.next'
  | .pop => ``Array.pop
  | .swap => ``Array.swap
  | .rawGetFast => ``String.Pos.Raw.get'
  | .thunkGet => ``Thunk.get
  | .swapIfInBounds => ``Array.swapIfInBounds
  | .memcmp => ``String.Slice.Pattern.Internal.memcmpStr
  | .memcmpLt => ``String.Slice.Pattern.Internal.memcmpStrLt
  | .memcmpCompare => ``String.Slice.Pattern.Internal.memcmpStrCompare
  | .internalLength => ``String.Internal.length
  | .internalGet => ``String.Internal.get
  | .internalNext => ``String.Internal.next
  | .internalAtEnd => ``String.Internal.atEnd
  | .internalByte => ``String.Internal.getUTF8Byte
  | .internalExtract => ``String.Internal.extract

/-- The C function of each operation (its `@[extern]` name). -/
def symbol : ArrayOp → String
  | .mkEmpty | .emptyWithCapacity => "lean_mk_empty_array_with_capacity"
  | .push => "lean_array_push"
  | .size => "lean_array_get_size"
  | .utf8ByteSize => "lean_string_utf8_byte_size"
  | .decEq => "lean_string_dec_eq"
  | .utf8Get | .internalGet => "lean_string_utf8_get"
  | .extract => "lean_string_utf8_extract_fast"
  | .rawExtract | .internalExtract => "lean_string_utf8_extract"
  | .getBorrowed => "lean_array_fget_borrowed"
  | .set => "lean_array_fset"
  | .usize => "lean_array_size"
  | .ugetBorrowed => "lean_array_uget_borrowed"
  | .uset => "lean_array_uset"
  | .getInternal => "lean_array_fget"
  | .uget => "lean_array_uget"
  | .utf8Next | .internalNext => "lean_string_utf8_next"
  | .utf8Prev => "lean_string_utf8_prev"
  | .replicate => "lean_mk_array"
  | .utf8Byte | .internalByte => "lean_string_get_byte_fast"
  | .decodeChar => "lean_string_utf8_get_fast"
  | .getBangBorrowed => "lean_array_get_borrowed"
  | .getBang => "lean_array_get"
  | .posNext => "lean_string_utf8_next_fast"
  | .atEnd | .internalAtEnd => "lean_string_utf8_at_end"
  | .length | .internalLength => "lean_string_length"
  | .rawNextFast => "lean_string_utf8_next_fast"
  | .pop => "lean_array_pop"
  | .swap => "lean_array_fswap"
  | .rawGetFast => "lean_string_utf8_get_fast"
  | .thunkGet => "lean_thunk_get_own"
  | .swapIfInBounds => "lean_array_swap"
  | .memcmp => "lean_string_memcmp"
  | .memcmpLt => "lean_string_memcmp_lt"
  | .memcmpCompare => "lean_string_memcmp_compare"

/-- The arguments of each operation that the C call drops (`true`), one entry per argument in
order: the erased type argument of the `Array` externs and of `Thunk.get`, and the erased
proof argument of `Array.getInternalBorrowed`, `Array.set`, `Array.ugetBorrowed`, `Array.uset`,
`Array.getInternal` and `Array.uget`, their last, and the two erased proofs of `Array.swap`, its
last two; the string externs drop none but the proof
argument of `String.getUTF8Byte`, `String.decodeChar`, `String.Pos.next`,
`String.Pos.Raw.next'` and `String.Pos.Raw.get'`, their last, and the two proof arguments of
`memcmpStr`, `memcmpStrLt` and `memcmpStrCompare`, their last two; an alias `String.Internal.*`
drops what the function with its C function drops. The C call passes the others. -/
def dropped : ArrayOp → List Bool
  | .mkEmpty | .emptyWithCapacity | .size | .usize | .pop | .thunkGet => [true, false]
  | .push | .replicate => [true, false, false]
  | .utf8ByteSize | .length | .internalLength => [false]
  | .decEq | .utf8Get | .utf8Next | .utf8Prev | .atEnd | .internalGet | .internalNext
  | .internalAtEnd => [false, false]
  | .utf8Byte | .decodeChar | .posNext | .rawNextFast | .rawGetFast | .internalByte =>
      [false, false, true]
  | .extract | .rawExtract | .internalExtract => [false, false, false]
  | .getBorrowed | .ugetBorrowed | .getInternal | .uget => [true, false, false, true]
  | .getBangBorrowed | .getBang | .swapIfInBounds => [true, false, false, false]
  | .set | .uset => [true, false, false, false, true]
  | .swap => [true, false, false, false, true, true]
  | .memcmp | .memcmpLt | .memcmpCompare => [false, false, false, false, false, true, true]

/-- The scalar type of the result of each operation whose result is no object: `UInt8` for the
`Bool` of `String.decEq`, `String.Pos.Raw.atEnd`, `memcmpStr` and `memcmpStrLt`, the byte of
`String.getUTF8Byte` and the `Ordering` of `memcmpStrCompare`, `UInt32` for the `Char` of
`String.Pos.Raw.get`, `String.decodeChar` and `String.Pos.Raw.get'`, `USize` for
`Array.usize`, and for an alias `String.Internal.*` that of the function with its C function. -/
def resultScalar : ArrayOp → Option Name
  | .decEq | .utf8Byte | .atEnd | .memcmp | .memcmpLt | .memcmpCompare | .internalByte
  | .internalAtEnd => some ``UInt8
  | .utf8Get | .decodeChar | .rawGetFast | .internalGet => some ``UInt32
  | .usize => some ``USize
  | _ => none

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The names of the table (`all.map name`) are distinct and none is a name of
`Source.primNames`, so the calls of the table are disjoint from the calls of `Source.Model.Prim`. -/
theorem names_facts : (all.map name).Nodup ∧ ∀ f ∈ all.map name, f ∉ primNames := by
  decide +kernel

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The name of an operation determines the operation. -/
theorem name_inj {op op' : ArrayOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide +kernel)

/-- No name of the table is a name of `Source.primNames`. -/
theorem name_not_mem (op : ArrayOp) : op.name ∉ primNames :=
  names_facts.2 _ (List.mem_map_of_mem (mem_all op))

end ArrayOp

/-! ## The source steps -/

/-- Two strings with the same UTF-8 bytes followed by the terminator
(`CertiLean.Runtime.stringRuntimeBytes`) are equal. -/
theorem _root_.CertiLean.Runtime.stringRuntimeBytes_inj {text text' : String} :
    stringRuntimeBytes text = stringRuntimeBytes text' ↔ text = text' := by
  constructor
  · intro same
    unfold stringRuntimeBytes at same
    exact String.toByteArray_inj.mp
      (ByteArray.ext (Array.toList_inj.mp (List.append_inj_left' same rfl)))
  · rintro rfl
    rfl

/-- The object of `lean_alloc_array(elements.length, capacity)` (lean.h:1033-1039) holding
`elements`: the single-threaded count one and the tag `LeanArray` with `m_other = 0` of
`lean_set_st_header`, and the payload of size `elements.length`. -/
def arrayObject (capacity : Nat) (elements : List Value) : HeapObject where
  header := { references := .singleThreaded 1, tag := SpecialTag.array.encode, other := 0 }
  payload := .array elements.length capacity elements

/-- The object size `sizeof(lean_array_object) + sizeof(void*) * capacity` of
`lean_alloc_array`, `24 + 8 * capacity` on LP64, fits in 64 bits: its checked multiplication and
addition (`lean_usize_mul_checked`, `lean_usize_add_checked`, lean.h:468-496) do not panic. -/
def CapacityFits (capacity : Nat) : Prop := 24 + 8 * capacity < 2 ^ 64

namespace ArrayOp

/-- The UTF-8 size of `c :: l` is the size of `c` and that of `l`. -/
private theorem encode_size_cons (c : Char) (l : List Char) :
    (c :: l).utf8Encode.size = c.utf8Size + l.utf8Encode.size := by
  rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton]
  simp

/-- `extract.go₂` from `i` stops at the end `e` of the prefix `m` when `e` is `i` plus its UTF-8
size. -/
private theorem extract_go₂_append (m r : List Char) (i e : String.Pos.Raw)
    (stops : e.byteIdx = i.byteIdx + m.utf8Encode.size) :
    String.Pos.Raw.extract.go₂ (m ++ r) i e = m := by
  induction m generalizing i with
  | nil =>
      obtain rfl : e = i := String.Pos.Raw.ext (by simpa using stops)
      cases r <;> simp [String.Pos.Raw.extract.go₂]
  | cons c m ih =>
      rw [List.cons_append, String.Pos.Raw.extract.go₂, ite_eq_right, ih (i + c)]
      · simp only [String.Pos.Raw.byteIdx_add_char]
        rw [encode_size_cons] at stops
        omega
      · intro same
        rw [same, encode_size_cons] at stops
        have := c.utf8Size_pos
        omega

/-- `extract.go₁` from `i` skips the prefix `p` when the start `b` is `i` plus its UTF-8 size. -/
private theorem extract_go₁_append (p rest : List Char) (i b e : String.Pos.Raw)
    (starts : b.byteIdx = i.byteIdx + p.utf8Encode.size) :
    String.Pos.Raw.extract.go₁ (p ++ rest) i b e = String.Pos.Raw.extract.go₂ rest b e := by
  induction p generalizing i with
  | nil =>
      obtain rfl : b = i := String.Pos.Raw.ext (by simpa using starts)
      cases rest <;> simp [String.Pos.Raw.extract.go₁, String.Pos.Raw.extract.go₂]
  | cons c p ih =>
      rw [List.cons_append, String.Pos.Raw.extract.go₁, ite_eq_right, ih (i + c)]
      · simp only [String.Pos.Raw.byteIdx_add_char]
        rw [encode_size_cons] at starts
        omega
      · intro same
        rw [← same, encode_size_cons] at starts
        have := c.utf8Size_pos
        omega

/-- The UTF-8 size of a prefix grows with its length. -/
private theorem encode_size_take_le (l : List Char) {i j : Nat} (le : i ≤ j) :
    (l.take i).utf8Encode.size ≤ (l.take j).utf8Encode.size := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [List.take_add, List.utf8Encode_append, ByteArray.size_append]
  omega

/-- The byte index of a position is the UTF-8 size of a prefix of the characters. -/
private theorem byteIdx_eq_take (text : String) (p : text.Pos) :
    ∃ i, p.offset.byteIdx = (text.toList.take i).utf8Encode.size := by
  obtain ⟨i, hi⟩ := String.Pos.Raw.isValid_iff_exists_take_toList.1 p.isValid
  exact ⟨i, by rw [hi, ← String.size_toByteArray, String.toByteArray_ofList]⟩

/-- **`String.Pos.Raw.extract` at two positions is `String.extract`.** At the byte indices of two
positions `start`, `stop` of `text`, the characters that `String.Pos.Raw.extract` collects (from the
character at `start` to the one at `stop`) are the characters whose UTF-8 bytes `String.extract`
slices: the source step of `ArrayOp.rawExtract` is that of `ArrayOp.extract`. -/
theorem rawExtract_eq_extract (text : String) (start stop : text.Pos) :
    String.Pos.Raw.extract text start.offset stop.offset = text.extract start stop := by
  show (if start.offset.byteIdx ≥ stop.offset.byteIdx then "" else
    String.ofList (String.Pos.Raw.extract.go₁ text.toList 0 start.offset stop.offset)) = _
  split
  · rename_i past
    symm
    rw [← String.toByteArray_eq_empty_iff, String.toByteArray_extract,
      ByteArray.extract_eq_empty_iff]
    exact Nat.le_trans (Nat.min_le_left _ _) past
  · rename_i before
    obtain ⟨i, hi⟩ := byteIdx_eq_take text start
    obtain ⟨j, hj⟩ := byteIdx_eq_take text stop
    have le : i ≤ j := by
      refine Nat.le_of_not_lt fun lt => before ?_
      have := encode_size_take_le text.toList (Nat.le_of_lt lt)
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    have split : text.toList = text.toList.take i ++ ((text.toList.drop i).take k ++
        text.toList.drop (i + k)) := by
      rw [← List.append_assoc, ← List.take_add, List.take_append_drop]
    have stopSize : stop.offset.byteIdx = start.offset.byteIdx +
        ((text.toList.drop i).take k).utf8Encode.size := by
      rw [hj, hi, List.take_add, List.utf8Encode_append, ByteArray.size_append]
    have bytes : text.toByteArray = (text.toList.take i).utf8Encode ++
        (((text.toList.drop i).take k).utf8Encode ++ (text.toList.drop (i + k)).utf8Encode) := by
      rw [← List.utf8Encode_append, ← List.utf8Encode_append, ← split,
        ← String.toByteArray_ofList, String.ofList_toList]
    rw [split, extract_go₁_append _ _ 0 _ _ (by rw [hi]; show _ = 0 + _; omega),
      extract_go₂_append _ _ _ _ stopSize]
    apply String.toByteArray_inj.1
    rw [String.toByteArray_extract, String.toByteArray_ofList, bytes, stopSize,
      ← Nat.add_zero start.offset.byteIdx, Nat.add_assoc, Nat.zero_add,
      ByteArray.extract_append_size_add' hi, ByteArray.extract_append_eq_left rfl]

/-- The `UInt8` result of the comparisons of string slices at an `Ordering`: the `Bool`
`o == .eq` for `memcmp` (`memcmpStr`), `o == .lt` for `memcmpLt` (`memcmpStrLt`), and the
constructor index of `o` for `memcmpCompare` (`memcmpStrCompare`). The catch-all 0 is never read:
`step` and the external steps take `memcmpCode op` only at these three operations. -/
def memcmpCode : ArrayOp → Ordering → UInt8
  | .memcmp, o => (o == .eq).toUInt8
  | .memcmpLt, o => (o == .lt).toUInt8
  | .memcmpCompare, .lt => 0
  | .memcmpCompare, .eq => 1
  | .memcmpCompare, .gt => 2
  | _, _ => 0

/-- The step of a comparison of string slices with the result `code`: two string objects with the
bytes `stringRuntimeBytes text` and `stringRuntimeBytes text'`, tagged positions `i`, `j` and a
tagged length `n` below `2 ^ 63` whose slices fit in the strings, and the two erased proof
arguments: the `UInt8` `code` of
`String.Slice.Pattern.Internal.memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n`, the state kept. -/
def MemcmpStep (code : Ordering → UInt8) (vs : List Value) (s s' : State) (r : Value) : Prop :=
  ∃ a b o o' size capacity length bytes size' capacity' length' bytes' text text' i j n p q,
    vs = [.heap a, .heap b, .tagged i, .tagged j, .tagged n, p, q] ∧ s.heap a = some o ∧
    o.payload = .string size capacity length bytes ∧ s.heap b = some o' ∧
    o'.payload = .string size' capacity' length' bytes' ∧ stringRuntimeBytes text = bytes ∧
    stringRuntimeBytes text' = bytes' ∧ i < bound ∧ j < bound ∧ n < bound ∧
    ∃ (left : (⟨i⟩ : String.Pos.Raw).increaseBy n ≤ text.rawEndPos)
      (right : (⟨j⟩ : String.Pos.Raw).increaseBy n ≤ text'.rawEndPos), s' = s ∧
      r = .scalar (.uint8 (code
        (String.Slice.Pattern.Internal.memcmpStrCompare text text' ⟨i⟩ ⟨j⟩ n left right)))

/-- The source step of each operation on its impure arguments (the erased type argument `t`
first, for the `Array` externs):
* `mkEmpty`, `emptyWithCapacity`: a tagged capacity `c` with `CapacityFits c` allocates
  `arrayObject c []`, the result is its address;
* `push`: an array object `a` with the single-threaded count one and a free slot, and an object
  value `v`: the state with the object's payload extended by `v`, the result `a`;
* `size`: an array object of size `n < 2 ^ 63`: the tagged `n`, the state kept;
* `utf8ByteSize`: a string object of size `size` (its UTF-8 bytes and the terminator) with
  `size - 1 < 2 ^ 63`: the tagged `size - 1`, the state kept;
* `decEq`: two string objects with the bytes `bytes` and `bytes'`: the `UInt8` 1 when
  `bytes = bytes'` and 0 otherwise, the state kept;
* `utf8Get`: a string object with the bytes `stringRuntimeBytes text` and a tagged position
  `n < 2 ^ 63` that is a valid position of `text` or at least its UTF-8 size: the `UInt32` code
  point of `String.Pos.Raw.get text ⟨n⟩`, the state kept;
* `utf8Next`: the arguments of `utf8Get` whose next position `String.Pos.Raw.next text ⟨n⟩` is
  below `2 ^ 63`: the tagged next position, the state kept;
* `utf8Prev`: the arguments of `utf8Get`: the tagged position `String.Pos.Raw.prev text ⟨n⟩`
  before `n`, the state kept;
* `extract`: a string object with the bytes `stringRuntimeBytes text` and two tagged byte
  indices of positions `start`, `stop` of `text` below `2 ^ 63`: allocates the fresh string object
  of `text.extract start stop` (`HeapObject.initialString`), the result is its address;
* `rawExtract`: the step of `extract`, the step of `String.Pos.Raw.extract` at the byte indices
  of two positions, where it is `String.extract` (`rawExtract_eq_extract`);
* `getBorrowed`: an array object of size `n` and a tagged index `i < n` whose element is an object
  value: the element, the state kept (the borrowed element: no count changes);
* `set`: an array object `a` with the single-threaded count one, a tagged index `i` below its size
  whose element is a tagged scalar, and an object value `v`: the state with element `i` of the
  object's payload replaced by `v`, the result `a` (the in-place write, which releases nothing);
* `usize`: an array object of size `n < 2 ^ 63`: the `USize` scalar `n` (`lean_array_size`, the
  unboxed size), the state kept;
* `ugetBorrowed`: the step of `getBorrowed` at a `USize` index `w` (`lean_array_uget_borrowed`, the
  unboxed index): an array object of size `n` with `w.toNat < n` whose element `w.toNat` is an
  object value: the element, the state kept;
* `uset`: the step of `set` at a `USize` index `w` (`lean_array_uset`, the unboxed index): element
  `w.toNat` of the exclusive array replaced by `v`, the result `a`;
* `getInternal`, `uget`, `getBang`: the reads of `getBorrowed`, `ugetBorrowed` and
  `getBangBorrowed` with the element's count incremented (`Increment`);
* `replicate`: a tagged size `n` with `CapacityFits n` and an object element `v`, tagged or with
  `0 < n` and `n - 1 ≤ 0x10000` (`LEAN_RC_INC_MAX`), allocate
  `arrayObject n (List.replicate n v)`, the result is its address, and then increment `v` by
  `n - 1` (`Increment`, nothing at a tagged `v`);
* `utf8Byte`: a string object with the bytes `stringRuntimeBytes text`, a tagged position
  `n < 2 ^ 63` before the end of `text` and the erased proof argument: the `UInt8` byte
  `text.getUTF8Byte ⟨n⟩ _`, the state kept;
* `decodeChar`: a string object with the bytes `stringRuntimeBytes text`, a tagged position
  `n < 2 ^ 63` where `ByteArray.utf8DecodeChar?` decodes a character and the erased proof
  argument: the `UInt32` code point of `text.decodeChar n _`, the state kept;
* `posNext`: a string object with the bytes `stringRuntimeBytes text`, the tagged byte index of a
  position `pos` of `text` other than its end and the erased proof argument `ne`: the tagged byte
  index of `pos.next ne` when it is below `2 ^ 63` (then that of `pos` is too), the state kept;
* `atEnd`: a string object with the bytes `stringRuntimeBytes text` and a tagged position
  `n < 2 ^ 63`: the `UInt8` of `String.Pos.Raw.atEnd text ⟨n⟩`, the state kept;
* `length`: a string object with the bytes `stringRuntimeBytes text` with
  `text.length < 2 ^ 63`: the tagged `text.length`, the state kept;
* `rawNextFast`: a string object with the bytes `stringRuntimeBytes text`, a tagged valid
  position `n` of `text` before its end and the erased proof argument `ne`: the tagged byte index
  of `String.Pos.Raw.next' text ⟨n⟩ ne` when it is below `2 ^ 63` (then `n` is too), the state
  kept;
* `pop`: an array object `a` with the single-threaded count one that is empty or whose last
  element is a tagged scalar: the state with the last element dropped from the object's payload,
  the result `a` (the in-place pop, which releases nothing);
* `swap`: an array object `a` with the single-threaded count one and two tagged indices `i` and
  `j` whose elements are `x` and `y`: the state with the payload's elements
  `(elements.set i y).set j x`, the result `a` (the in-place swap, which changes no count);
* `rawGetFast`: a string object with the bytes `stringRuntimeBytes text`, a tagged valid position
  `n < 2 ^ 63` of `text` before its end and the erased proof argument `ne`: the `UInt32` code
  point of `String.Pos.Raw.get' text ⟨n⟩ ne`, the state kept;
* `thunkGet`: a thunk object whose value `r` is computed (`lean_thunk_get_own` on a forced
  thunk): `r`, its count incremented by one (`Increment`);
* `swapIfInBounds`: an array object `a` and two tagged indices `i` and `j`, the result `a`: when
  the elements at `i` and `j` are `x` and `y` and `a` has the single-threaded count one, the state
  with the payload's elements `(elements.set i y).set j x` (the in-place swap of
  `lean_array_swap`, which changes no count); when `i` or `j` has no element, the state kept;
* `memcmp`, `memcmpLt`, `memcmpCompare`: the step `MemcmpStep` with the operation's `memcmpCode`;
* `internalLength`, `internalGet`, `internalNext`, `internalAtEnd`, `internalByte`,
  `internalExtract`: the steps of `length`, `utf8Get`, `utf8Next`, `atEnd`, `utf8Byte` and
  `rawExtract`, the operations with the same C function. -/
def Step : ArrayOp → List Value → State → State → Value → Prop
  | .mkEmpty, vs, s, s', r | .emptyWithCapacity, vs, s, s', r =>
      ∃ t c, vs = [t, .tagged c] ∧ CapacityFits c ∧ (s', r) = s.allocate (arrayObject c [])
  | .push, vs, s, s', r =>
      ∃ t a o v n c elements, vs = [t, .heap a, v] ∧ s.heap a = some o ∧
        o.header.references = .singleThreaded 1 ∧ o.payload = .array n c elements ∧ n < c ∧
        v.IsObject ∧
        s' = s.replaceObject a { o with payload := .array (n + 1) c (elements ++ [v]) } ∧
        r = .heap a
  | .size, vs, s, s', r =>
      ∃ t a o n c elements, vs = [t, .heap a] ∧ s.heap a = some o ∧
        o.payload = .array n c elements ∧ n < bound ∧ s' = s ∧ r = .tagged n
  | .usize, vs, s, s', r =>
      ∃ t a o n c elements, vs = [t, .heap a] ∧ s.heap a = some o ∧
        o.payload = .array n c elements ∧ n < bound ∧ s' = s ∧
        r = .scalar (.usize (UInt64.ofNat n))
  | .utf8ByteSize, vs, s, s', r =>
      ∃ a o size capacity length bytes, vs = [.heap a] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ size - 1 < bound ∧ s' = s ∧
        r = .tagged (size - 1)
  | .decEq, vs, s, s', r =>
      ∃ a b o o' size capacity length bytes size' capacity' length' bytes',
        vs = [.heap a, .heap b] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ s.heap b = some o' ∧
        o'.payload = .string size' capacity' length' bytes' ∧ s' = s ∧
        r = .scalar (.uint8 (if bytes = bytes' then 1 else 0))
  | .utf8Get, vs, s, s', r | .internalGet, vs, s, s', r =>
      ∃ a o size capacity length bytes text n, vs = [.heap a, .tagged n] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ stringRuntimeBytes text = bytes ∧
        n < bound ∧ ((⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n) ∧ s' = s ∧
        r = .scalar (.uint32 (String.Pos.Raw.get text ⟨n⟩).val)
  | .extract, vs, s, s', r | .rawExtract, vs, s, s', r | .internalExtract, vs, s, s', r =>
      ∃ a o size capacity length bytes text b e, vs = [.heap a, .tagged b, .tagged e] ∧
        s.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
        stringRuntimeBytes text = bytes ∧ b < bound ∧ e < bound ∧
        ∃ start stop : text.Pos, start.offset.byteIdx = b ∧ stop.offset.byteIdx = e ∧
          (s', r) = s.allocate (HeapObject.initialString (text.extract start stop))
  | .getBorrowed, vs, s, s', r =>
      ∃ t a o n c elements i p, vs = [t, .heap a, .tagged i, p] ∧ s.heap a = some o ∧
        o.payload = .array n c elements ∧ i < n ∧ elements[i]? = some r ∧ r.IsObject ∧ s' = s
  | .set, vs, s, s', r =>
      ∃ t a o i v p n c elements k, vs = [t, .heap a, .tagged i, v, p] ∧ s.heap a = some o ∧
        o.header.references = .singleThreaded 1 ∧ o.payload = .array n c elements ∧ i < n ∧
        elements[i]? = some (.tagged k) ∧ v.IsObject ∧
        s' = s.replaceObject a { o with payload := .array n c (elements.set i v) } ∧ r = .heap a
  | .ugetBorrowed, vs, s, s', r =>
      ∃ t a o n c elements w p, vs = [t, .heap a, .scalar (.usize w), p] ∧
        s.heap a = some o ∧ o.payload = .array n c elements ∧ w.toNat < n ∧
        elements[w.toNat]? = some r ∧ r.IsObject ∧ s' = s
  | .uset, vs, s, s', r =>
      ∃ t a o w v p n c elements k, vs = [t, .heap a, .scalar (.usize w), v, p] ∧
        s.heap a = some o ∧ o.header.references = .singleThreaded 1 ∧
        o.payload = .array n c elements ∧ w.toNat < n ∧ elements[w.toNat]? = some (.tagged k) ∧
        v.IsObject ∧
        s' = s.replaceObject a { o with payload := .array n c (elements.set w.toNat v) } ∧
        r = .heap a
  | .getInternal, vs, s, s', r =>
      ∃ t a o n c elements i p, vs = [t, .heap a, .tagged i, p] ∧ s.heap a = some o ∧
        o.payload = .array n c elements ∧ i < n ∧ elements[i]? = some r ∧ r.IsObject ∧
        Increment r 1 true false s s'
  | .uget, vs, s, s', r =>
      ∃ t a o n c elements w p, vs = [t, .heap a, .scalar (.usize w), p] ∧
        s.heap a = some o ∧ o.payload = .array n c elements ∧ w.toNat < n ∧
        elements[w.toNat]? = some r ∧ r.IsObject ∧ Increment r 1 true false s s'
  | .utf8Next, vs, s, s', r | .internalNext, vs, s, s', r =>
      ∃ a o size capacity length bytes text n, vs = [.heap a, .tagged n] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ stringRuntimeBytes text = bytes ∧
        (String.Pos.Raw.next text ⟨n⟩).byteIdx < bound ∧
        ((⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n) ∧ s' = s ∧
        r = .tagged (String.Pos.Raw.next text ⟨n⟩).byteIdx
  | .utf8Prev, vs, s, s', r =>
      ∃ a o size capacity length bytes text n, vs = [.heap a, .tagged n] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ stringRuntimeBytes text = bytes ∧
        n < bound ∧ ((⟨n⟩ : String.Pos.Raw).IsValid text ∨ text.utf8ByteSize ≤ n) ∧ s' = s ∧
        r = .tagged (String.Pos.Raw.prev text ⟨n⟩).byteIdx
  | .replicate, vs, s, s', r =>
      ∃ t n v s₁, vs = [t, .tagged n, v] ∧ CapacityFits n ∧ v.IsObject ∧
        ((∃ k, v = .tagged k) ∨ 0 < n ∧ n - 1 ≤ 0x10000) ∧
        (s₁, r) = s.allocate (arrayObject n (List.replicate n v)) ∧
        Increment v (n - 1) true false s₁ s'
  | .utf8Byte, vs, s, s', r | .internalByte, vs, s, s', r =>
      ∃ a o size capacity length bytes text n p, vs = [.heap a, .tagged n, p] ∧
        s.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
        stringRuntimeBytes text = bytes ∧ n < bound ∧
        ∃ before : (⟨n⟩ : String.Pos.Raw) < text.rawEndPos, s' = s ∧
          r = .scalar (.uint8 (text.getUTF8Byte ⟨n⟩ before))
  | .decodeChar, vs, s, s', r =>
      ∃ a o size capacity length bytes text n p, vs = [.heap a, .tagged n, p] ∧
        s.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
        stringRuntimeBytes text = bytes ∧ n < bound ∧
        ∃ valid : (text.toByteArray.utf8DecodeChar? n).isSome, s' = s ∧
          r = .scalar (.uint32 (text.decodeChar n valid).val)
  | .getBangBorrowed, vs, s, s', r =>
      ∃ t a o n c elements i d, vs = [t, d, .heap a, .tagged i] ∧ s.heap a = some o ∧
        o.payload = .array n c elements ∧ i < n ∧ elements[i]? = some r ∧ r.IsObject ∧ s' = s
  | .getBang, vs, s, s', r =>
      ∃ t a o n c elements i d, vs = [t, d, .heap a, .tagged i] ∧ s.heap a = some o ∧
        o.payload = .array n c elements ∧ i < n ∧ elements[i]? = some r ∧ r.IsObject ∧
        Increment r 1 true false s s'
  | .posNext, vs, s, s', r =>
      ∃ a o size capacity length bytes text n p, vs = [.heap a, .tagged n, p] ∧
        s.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
        stringRuntimeBytes text = bytes ∧
        ∃ (pos : text.Pos) (ne : pos ≠ text.endPos), pos.offset.byteIdx = n ∧
          (pos.next ne).offset.byteIdx < bound ∧ s' = s ∧
          r = .tagged (pos.next ne).offset.byteIdx
  | .atEnd, vs, s, s', r | .internalAtEnd, vs, s, s', r =>
      ∃ a o size capacity length bytes text n, vs = [.heap a, .tagged n] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ stringRuntimeBytes text = bytes ∧
        n < bound ∧ s' = s ∧ r = .scalar (.uint8 (String.Pos.Raw.atEnd text ⟨n⟩).toUInt8)
  | .length, vs, s, s', r | .internalLength, vs, s, s', r =>
      ∃ a o size capacity length bytes text, vs = [.heap a] ∧ s.heap a = some o ∧
        o.payload = .string size capacity length bytes ∧ stringRuntimeBytes text = bytes ∧
        text.length < bound ∧ s' = s ∧ r = .tagged text.length
  | .rawNextFast, vs, s, s', r =>
      ∃ a o size capacity length bytes text n p, vs = [.heap a, .tagged n, p] ∧
        s.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
        stringRuntimeBytes text = bytes ∧ (⟨n⟩ : String.Pos.Raw).IsValid text ∧
        ∃ ne : ¬ String.Pos.Raw.atEnd text ⟨n⟩,
          (String.Pos.Raw.next' text ⟨n⟩ ne).byteIdx < bound ∧ s' = s ∧
          r = .tagged (String.Pos.Raw.next' text ⟨n⟩ ne).byteIdx
  | .pop, vs, s, s', r =>
      ∃ t a o n c elements, vs = [t, .heap a] ∧ s.heap a = some o ∧
        o.header.references = .singleThreaded 1 ∧ o.payload = .array n c elements ∧
        (n = 0 ∨ ∃ k, elements[n - 1]? = some (.tagged k)) ∧
        s' = s.replaceObject a { o with payload := .array (n - 1) c elements.dropLast } ∧
        r = .heap a
  | .swap, vs, s, s', r =>
      ∃ t a o i j p q n c elements x y, vs = [t, .heap a, .tagged i, .tagged j, p, q] ∧
        s.heap a = some o ∧ o.header.references = .singleThreaded 1 ∧
        o.payload = .array n c elements ∧ elements[i]? = some x ∧ elements[j]? = some y ∧
        s' = s.replaceObject a { o with payload := .array n c ((elements.set i y).set j x) } ∧
        r = .heap a
  | .rawGetFast, vs, s, s', r =>
      ∃ a o size capacity length bytes text n p, vs = [.heap a, .tagged n, p] ∧
        s.heap a = some o ∧ o.payload = .string size capacity length bytes ∧
        stringRuntimeBytes text = bytes ∧ n < bound ∧ (⟨n⟩ : String.Pos.Raw).IsValid text ∧
        ∃ ne : ¬ String.Pos.Raw.atEnd text ⟨n⟩, s' = s ∧
          r = .scalar (.uint32 (String.Pos.Raw.get' text ⟨n⟩ ne).val)
  | .thunkGet, vs, s, s', r =>
      ∃ t a o closure, vs = [t, .heap a] ∧ s.heap a = some o ∧
        o.payload = .thunk (some r) closure ∧ r.IsObject ∧ Increment r 1 true false s s'
  | .swapIfInBounds, vs, s, s', r =>
      ∃ t a o i j n c elements, vs = [t, .heap a, .tagged i, .tagged j] ∧
        s.heap a = some o ∧ o.payload = .array n c elements ∧ r = .heap a ∧
        ((∃ x y, o.header.references = .singleThreaded 1 ∧ elements[i]? = some x ∧
            elements[j]? = some y ∧
            s' = s.replaceObject a { o with payload := .array n c ((elements.set i y).set j x) }) ∨
          ((elements[i]? = none ∨ elements[j]? = none) ∧ s' = s))
  | .memcmp, vs, s, s', r => MemcmpStep (memcmpCode .memcmp) vs s s' r
  | .memcmpLt, vs, s, s', r => MemcmpStep (memcmpCode .memcmpLt) vs s s' r
  | .memcmpCompare, vs, s, s', r => MemcmpStep (memcmpCode .memcmpCompare) vs s s' r

end ArrayOp

/-- The `Array` table: the operations `ArrayOp` with their names, C functions, drop masks and
steps. -/
def ArrayOp.table : CallTable ArrayOp :=
  ⟨ArrayOp.name, ArrayOp.symbol, ArrayOp.dropped, ArrayOp.Step, ArrayOp.name_inj⟩

/-- The primitives `p` with the calls of the `Array` table added to its calls. -/
def _root_.CertiLean.Runtime.Primitives.withArrayCalls (p : Primitives) : Primitives :=
  p.withTable ArrayOp.table

/-- **At the source model a call of an `Array` extern of the table is its step.** At
`Source.Model.prims` with the `Array` calls, a call of `op.name` is exactly a step of `op`: no
name of the table has a `Prim` step (`ArrayOp.name_not_mem`), and the names of the table are
distinct (`ArrayOp.name_inj`). -/
theorem call_withArrayCalls_prims (op : ArrayOp) {vs : List Value} {s s' : State} {r : Value} :
    prims.withArrayCalls.call op.name vs s s' r ↔ op.Step vs s s' r :=
  CallTable.call_withTable_of_stuck ArrayOp.table op fun _ _ _ _ =>
    Prim.not_of_not_mem op.name_not_mem

/-- **A name outside both tables has no call.** At `Source.Model.prims` with the `Array` calls, a
name that is neither in `Source.primNames` nor a name of the `Array` table has no call, so a body
that calls it has no source run. -/
theorem not_call_withArrayCalls_prims {f : Name} (prim : f ∉ primNames)
    (array : f ∉ ArrayOp.all.map ArrayOp.name) {vs : List Value} {s s' : State} {r : Value} :
    ¬ prims.withArrayCalls.call f vs s s' r := by
  rintro (call | ⟨op, rfl, -⟩)
  · exact Prim.not_of_not_mem prim call
  · exact array (List.mem_map_of_mem (ArrayOp.mem_all op))

namespace ArrayOp

/-- An array object made by `lean_alloc_array` is valid. -/
theorem arrayObject_valid {capacity : Nat} {elements : List Value}
    (le : elements.length ≤ capacity) (objects : allObjectValues elements) :
    (arrayObject capacity elements).Valid RuntimeLimits.lean64 :=
  ⟨by simp [arrayObject, RefCount.Live], rfl, Or.inl rfl, le, rfl, objects⟩

/-- **The frame of an increment by one.** From a state with the invariant the increment by one of
a value `r` keeps the invariant and the locals, does not lower `next`, and keeps every object other
than `r`. -/
theorem increment_frame {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (increment : Increment r 1 true false s s') :
    Inv s' ∧ (∀ x, s'.read x = s.read x) ∧ s.next ≤ s'.next ∧
      ∀ a o, s.heap a = some o → r ≠ .heap a → .heap a ∉ vs → s'.heap a = some o := by
  cases increment with
  | taggedChecked => exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | heap lookup =>
    rename_i a
    refine ⟨fun b o' found' => ?_, fun _ => rfl, Nat.le_refl _, fun b o' found' ne _ => ?_⟩
    · by_cases same : b = a
      · subst same
        exact hs _ _ lookup
      · exact hs b o' (by simpa [State.replaceObject, Heap.insert, same] using found')
    · have : b ≠ a := fun same => ne (same ▸ rfl)
      simpa [State.replaceObject, Heap.insert, this] using found'

/-- **The frame of a replaced object.** From a state with the invariant the replacement of the
object at `a` keeps the invariant and the locals, does not lower `next`, and keeps every object
other than that at `a`. -/
theorem replaceObject_frame {vs : List Value} {s : State} (hs : Inv s) {a : Address}
    {o o' : HeapObject} (found : s.heap a = some o) :
    Inv (s.replaceObject a o') ∧ (∀ x, (s.replaceObject a o').read x = s.read x) ∧
      s.next ≤ (s.replaceObject a o').next ∧
      ∀ b ob, s.heap b = some ob → Value.heap a ≠ .heap b → .heap b ∉ vs →
        (s.replaceObject a o').heap b = some ob := by
  refine ⟨fun b o'' found' => ?_, fun _ => rfl, Nat.le_refl _, fun b o'' found' ne _ => ?_⟩
  · by_cases same : b = a
    · subst same
      exact hs _ _ found
    · exact hs b o'' (by simpa [State.replaceObject, Heap.insert, same] using found')
  · have : b ≠ a := fun same => ne (same ▸ rfl)
    simpa [State.replaceObject, Heap.insert, this] using found'

/-- **The frame of a step.** From a state with the invariant every step keeps the invariant and
the locals, does not lower `next`, and keeps every object other than its result and its
arguments. -/
theorem Step.frame {op : ArrayOp} {vs : List Value} {s s' : State} {r : Value} (hs : Inv s)
    (step : op.Step vs s s' r) :
    Inv s' ∧ (∀ x, s'.read x = s.read x) ∧ s.next ≤ s'.next ∧
      ∀ a o, s.heap a = some o → r ≠ .heap a → .heap a ∉ vs → s'.heap a = some o := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
    obtain ⟨_, _, _, _, allocated⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
    obtain ⟨grow, inv, reads⟩ := allocate_frame s hs (arrayObject _ [])
    exact ⟨inv, reads, grow.1, fun a o found _ _ => grow.2 a o found⟩
  | push =>
    obtain ⟨_, a, o, _, _, _, _, _, found, _, _, _, _, rfl, rfl⟩ := step
    exact replaceObject_frame hs found
  | size | usize =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | utf8ByteSize =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | decEq =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | utf8Byte | decodeChar | internalByte =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | posNext =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | atEnd | internalAtEnd =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | length | internalLength =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | rawNextFast | rawGetFast =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | extract | rawExtract | internalExtract =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
    obtain ⟨grow, inv, reads⟩ := allocate_frame s hs (HeapObject.initialString _)
    exact ⟨inv, reads, grow.1, fun a o found _ _ => grow.2 a o found⟩
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | set | uset =>
    obtain ⟨_, a, o, _, _, _, _, _, _, _, _, found, _, _, _, _, _, rfl, rfl⟩ := step
    exact replaceObject_frame hs found
  | getInternal | uget | getBang =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _got, _object, increment⟩ := step
    exact increment_frame hs increment
  | thunkGet =>
    obtain ⟨_, _, _, _, _, _, _, _, increment⟩ := step
    exact increment_frame hs increment
  | replicate =>
    obtain ⟨_, n, v, _, rfl, _, _, _, allocated, increment⟩ := step
    obtain ⟨grow, inv, reads⟩ := allocate_frame s hs (arrayObject n (List.replicate n v))
    rw [← allocated] at grow inv reads
    dsimp only at grow inv reads
    cases increment with
    | taggedChecked => exact ⟨inv, reads, grow.1, fun a o found _ _ => grow.2 a o found⟩
    | @heap object b _ _ _ lookup =>
      refine ⟨fun c o' found' => ?_, fun x => reads x, grow.1, fun c o' found' _ notArgument => ?_⟩
      · by_cases same : c = b
        · subst same
          exact inv _ _ lookup
        · exact inv c o' (by simpa [State.replaceObject, Heap.insert, same] using found')
      · have : c ≠ b := fun same => notArgument (by simp [same])
        simpa [State.replaceObject, Heap.insert, this] using grow.2 c o' found'
  | pop =>
    obtain ⟨_, a, o, _, _, _, _, found, _, _, _, rfl, rfl⟩ := step
    exact replaceObject_frame hs found
  | swap =>
    obtain ⟨_, a, o, _, _, _, _, _, _, _, _, _, _, found, _, _, _, _, rfl, rfl⟩ := step
    exact replaceObject_frame hs found
  | swapIfInBounds =>
    obtain ⟨_, a, o, _, _, _, _, _, _, found, _, rfl, ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩⟩ := step
    · exact replaceObject_frame hs found
    · exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩
  | memcmp | memcmpLt | memcmpCompare =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, rfl, rfl⟩ := step
    exact ⟨hs, fun _ => rfl, Nat.le_refl _, fun _ _ found _ _ => found⟩

/-- **Every step keeps the validity of the state.** The fresh object of an empty array is valid
(`arrayObject_valid`), and a push keeps its object valid: the size grows by one up to the
capacity and the pushed value is an object; so does a pop: the size falls by one and the elements
left are objects, and a swap: the size is kept and its elements are elements of the object. -/
theorem Step.wellFormed {op : ArrayOp} {vs : List Value} {s s' : State} {r : Value}
    (hs : s.WellFormed RuntimeLimits.lean64) (step : op.Step vs s s' r) :
    s'.WellFormed RuntimeLimits.lean64 := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
    obtain ⟨_, _, _, _, allocated⟩ := step
    obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
    exact s.allocate_wellFormed _ hs (arrayObject_valid (Nat.zero_le _) (by simp [allObjectValues]))
  | push =>
    obtain ⟨_, a, o, v, n, c, elements, _, found, _, payload, room, object, rfl, _⟩ := step
    have valid := hs.validObjects a o found
    simp only [HeapObject.Valid, payload] at valid
    obtain ⟨live, tag, other, -, length, objects⟩ := valid
    refine s.replaceObject_wellFormed a o _ hs found ⟨live, tag, other, room, by simp [length], ?_⟩
    intro w member
    rcases List.mem_append.mp member with old | new
    · exact objects w old
    · rw [List.mem_singleton.mp new]
      exact object
  | size | usize =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | utf8ByteSize =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | decEq =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | utf8Byte | decodeChar | internalByte =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | posNext =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | atEnd | internalAtEnd =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | length | internalLength =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | rawNextFast | rawGetFast =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := step
    exact hs
  | extract | rawExtract | internalExtract =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
    obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
    exact s.allocate_wellFormed _ hs (HeapObject.initialString_valid _)
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    exact hs
  | set | uset =>
    obtain ⟨_, a, o, _, v, _, _, _, elements, _, _, found, _, payload, _, _, object, rfl, _⟩ :=
      step
    have valid := hs.validObjects a o found
    simp only [HeapObject.Valid, payload] at valid
    obtain ⟨live, tag, other, le, length, objects⟩ := valid
    refine s.replaceObject_wellFormed a o _ hs found ⟨live, tag, other, le, by simp [length], ?_⟩
    intro w member
    rcases List.mem_or_eq_of_mem_set member with old | new
    · exact objects w old
    · rw [new]
      exact object
  | getInternal | uget | getBang =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, increment⟩ := step
    exact Increment.preserves_wellFormed _ _ _ _ _ _ increment hs
  | thunkGet =>
    obtain ⟨_, _, _, _, _, _, _, _, increment⟩ := step
    exact Increment.preserves_wellFormed _ _ _ _ _ _ increment hs
  | replicate =>
    obtain ⟨_, _, _, _, _, _, object, _, allocated, increment⟩ := step
    obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
    exact Increment.preserves_wellFormed _ _ _ _ _ _ increment
      (s.allocate_wellFormed _ hs (arrayObject_valid (by simp)
        (fun _ member => by rw [List.eq_of_mem_replicate member]; exact object)))
  | pop =>
    obtain ⟨_, a, o, n, c, elements, _, found, _, payload, _, rfl, _⟩ := step
    have valid := hs.validObjects a o found
    simp only [HeapObject.Valid, payload] at valid
    obtain ⟨live, tag, other, le, length, objects⟩ := valid
    exact s.replaceObject_wellFormed a o _ hs found ⟨live, tag, other, by omega, by simp [length],
      fun w member => objects w (List.dropLast_subset _ member)⟩
  | swap =>
    obtain ⟨_, a, o, _, _, _, _, n, c, elements, x, y, _, found, _, payload, gotI, gotJ, rfl, _⟩ :=
      step
    have valid := hs.validObjects a o found
    simp only [HeapObject.Valid, payload] at valid
    obtain ⟨live, tag, other, le, length, objects⟩ := valid
    refine s.replaceObject_wellFormed a o _ hs found ⟨live, tag, other, by simpa using le,
      by simp [length], fun w member => ?_⟩
    rcases List.mem_or_eq_of_mem_set member with inner | rfl
    · rcases List.mem_or_eq_of_mem_set inner with old | rfl
      · exact objects w old
      · exact objects _ (List.mem_of_getElem? gotJ)
    · exact objects _ (List.mem_of_getElem? gotI)
  | swapIfInBounds =>
    obtain ⟨_, a, o, _, _, n, c, elements, _, found, payload, _,
      ⟨x, y, _, gotI, gotJ, rfl⟩ | ⟨_, rfl⟩⟩ := step
    · have valid := hs.validObjects a o found
      simp only [HeapObject.Valid, payload] at valid
      obtain ⟨live, tag, other, le, length, objects⟩ := valid
      refine s.replaceObject_wellFormed a o _ hs found ⟨live, tag, other, by simpa using le,
        by simp [length], fun w member => ?_⟩
      rcases List.mem_or_eq_of_mem_set member with inner | rfl
      · rcases List.mem_or_eq_of_mem_set inner with old | rfl
        · exact objects w old
        · exact objects _ (List.mem_of_getElem? gotJ)
      · exact objects _ (List.mem_of_getElem? gotI)
    · exact hs
  | memcmp | memcmpLt | memcmpCompare =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, rfl, _⟩ := step
    exact hs

/-- **A step of an operation of the table keeps the locals.** Every source step of every operation
`op` of the table reads every local of its final state as of its first state: the reads keep the
state, the allocating operations only allocate, and the owned reads only raise a count
(`Increment.preserves_read`). -/
theorem Step.reads {op : ArrayOp} {values : List Value} {state finalState : State}
    {result : Value} (step : op.Step values state finalState result) :
    ∀ fvarId, finalState.read fvarId = state.read fvarId := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
      obtain ⟨_, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact fun _ => rfl
  | push =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | size | utf8ByteSize | usize =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | decEq =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | utf8Byte | decodeChar | internalByte =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | posNext =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | atEnd | internalAtEnd =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | length | internalLength =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | rawNextFast | rawGetFast =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | extract | rawExtract | internalExtract =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, allocated⟩ := step
      obtain ⟨rfl, -⟩ := Prod.mk.inj allocated
      exact fun _ => rfl
  | getBorrowed | ugetBorrowed | getBangBorrowed =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact fun _ => rfl
  | set | uset =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | getInternal | uget | getBang =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, increment⟩ := step
      exact Increment.preserves_read _ _ _ _ _ _ increment
  | thunkGet =>
      obtain ⟨_, _, _, _, _, _, _, _, increment⟩ := step
      exact Increment.preserves_read _ _ _ _ _ _ increment
  | replicate =>
      obtain ⟨_, n, v, middle, _, _, _, _, allocated, increment⟩ := step
      obtain rfl : middle = (state.allocate
          (arrayObject n (List.replicate n v))).1 :=
        congrArg Prod.fst allocated
      exact fun x => (Increment.preserves_read _ _ _ _ _ _ increment x :)
  | pop =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | swap =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ := step
      exact fun _ => rfl
  | swapIfInBounds =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩⟩ := step <;>
        exact fun _ => rfl
  | memcmp | memcmpLt | memcmpCompare =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, rfl, -⟩ := step
      exact fun _ => rfl

/-- **An increment by one is a function of its state**: two increments by one of the same value
from the same state end in the same state. -/
theorem increment_unique {r : Value} {s s₁ s₂ : State} (first : Increment r 1 true false s s₁)
    (second : Increment r 1 true false s s₂) : s₁ = s₂ := by
  cases first with
  | taggedChecked => cases second; rfl
  | heap lookup =>
    cases second with
    | heap lookup' =>
      rw [lookup] at lookup'
      cases lookup'
      rfl

/-- **Every step is deterministic.** -/
theorem Step.unique {op : ArrayOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (step₁ : op.Step vs s s₁ r₁) (step₂ : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
    obtain ⟨t, c, rfl, _, allocated⟩ := step₁
    obtain ⟨t', c', same, _, allocated'⟩ := step₂
    obtain ⟨rfl, rfl⟩ : t = t' ∧ c = c' := by simpa using same
    exact Prod.mk.inj (allocated.trans allocated'.symm)
  | push =>
    obtain ⟨t, a, o, v, n, c, elements, rfl, found, _, payload, _, _, rfl, rfl⟩ := step₁
    obtain ⟨t', a', o', v', n', c', elements', same, found', _, payload', _, _, rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ a = a' ∧ v = v' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    exact ⟨rfl, rfl⟩
  | size | usize =>
    obtain ⟨t, a, o, n, c, elements, rfl, found, payload, _, rfl, rfl⟩ := step₁
    obtain ⟨t', a', o', n', c', elements', same, found', payload', _, rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl⟩ : t = t' ∧ a = a' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    exact ⟨rfl, rfl⟩
  | utf8ByteSize =>
    obtain ⟨a, o, size, _, _, _, rfl, found, payload, _, rfl, rfl⟩ := step₁
    obtain ⟨a', o', size', _, _, _, same, found', payload', _, rfl, rfl⟩ := step₂
    obtain rfl : a = a' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, -⟩ := Payload.string.inj payload'
    exact ⟨rfl, rfl⟩
  | decEq =>
    obtain ⟨a, b, o, o', _, _, _, bytes, _, _, _, bytes', rfl, found, payload, found', payload',
      rfl, rfl⟩ := step₁
    obtain ⟨a₂, b₂, o₂, o₂', _, _, _, bytes₂, _, _, _, bytes₂', same, found₂, payload₂, found₂',
      payload₂', rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl⟩ : a = a₂ ∧ b = b₂ := by simpa using same
    rw [found] at found₂
    rw [found'] at found₂'
    cases found₂
    cases found₂'
    rw [payload] at payload₂
    rw [payload'] at payload₂'
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂'
    exact ⟨rfl, rfl⟩
  | utf8Get | utf8Next | utf8Prev | internalGet | internalNext =>
    obtain ⟨a, o, _, _, _, bytes, text, n, rfl, found, payload, encoded, _, _, rfl, rfl⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, n₂, same, found₂, payload₂, encoded₂, _, _, rfl,
      rfl⟩ := step₂
    obtain ⟨rfl, rfl⟩ : a = a₂ ∧ n = n₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    exact ⟨rfl, rfl⟩
  | utf8Byte | decodeChar | internalByte =>
    obtain ⟨a, o, _, _, _, bytes, text, n, p, rfl, found, payload, encoded, _, _, rfl, rfl⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, n₂, p₂, same, found₂, payload₂, encoded₂, _, _, rfl,
      rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : a = a₂ ∧ n = n₂ ∧ p = p₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    exact ⟨rfl, rfl⟩
  | extract | rawExtract | internalExtract =>
    obtain ⟨a, o, _, _, _, bytes, text, _, _, rfl, found, payload, encoded, _, _, start, stop, rfl,
      rfl, allocated⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, b₂, e₂, same, found₂, payload₂, encoded₂, _, _, start₂,
      stop₂, starts, stops, allocated₂⟩ := step₂
    obtain ⟨rfl, startSame, stopSame⟩ :
        a = a₂ ∧ start.offset.byteIdx = b₂ ∧ stop.offset.byteIdx = e₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    obtain rfl : start = start₂ :=
      String.Pos.ext (String.Pos.Raw.ext (startSame.trans starts.symm))
    obtain rfl : stop = stop₂ := String.Pos.ext (String.Pos.Raw.ext (stopSame.trans stops.symm))
    exact Prod.mk.inj (allocated.trans allocated₂.symm)
  | getBorrowed | ugetBorrowed =>
    obtain ⟨t, a, o, n, c, elements, i, p, rfl, found, payload, _, got, _, rfl⟩ := step₁
    obtain ⟨t', a', o', n', c', elements', i', p', same, found', payload', _, got', _, rfl⟩ :=
      step₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t = t' ∧ a = a' ∧ i = i' ∧ p = p' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    exact ⟨rfl, Option.some.inj (got.symm.trans got')⟩
  | getBangBorrowed =>
    obtain ⟨t, a, o, n, c, elements, i, d, rfl, found, payload, _, got, _, rfl⟩ := step₁
    obtain ⟨t', a', o', n', c', elements', i', d', same, found', payload', _, got', _, rfl⟩ :=
      step₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t = t' ∧ d = d' ∧ a = a' ∧ i = i' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    exact ⟨rfl, Option.some.inj (got.symm.trans got')⟩
  | set | uset =>
    obtain ⟨t, a, o, i, v, p, n, c, elements, k, rfl, found, _, payload, _, _, _, rfl, rfl⟩ :=
      step₁
    obtain ⟨t', a', o', i', v', p', n', c', elements', k', same, found', _, payload', _, _, _, rfl,
      rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : t = t' ∧ a = a' ∧ i = i' ∧ v = v' ∧ p = p' := by
      simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    exact ⟨rfl, rfl⟩
  | getInternal | uget =>
    obtain ⟨t, a, o, n, c, elements, i, p, rfl, found, payload, _, got, _, increment⟩ := step₁
    obtain ⟨t', a', o', n', c', elements', i', p', same, found', payload', _, got', _,
      increment'⟩ := step₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t = t' ∧ a = a' ∧ i = i' ∧ p = p' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    obtain rfl := Option.some.inj (got.symm.trans got')
    exact ⟨increment_unique increment increment', rfl⟩
  | getBang =>
    obtain ⟨t, a, o, n, c, elements, i, d, rfl, found, payload, _, got, _, increment⟩ := step₁
    obtain ⟨t', a', o', n', c', elements', i', d', same, found', payload', _, got', _,
      increment'⟩ := step₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t = t' ∧ d = d' ∧ a = a' ∧ i = i' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    obtain rfl := Option.some.inj (got.symm.trans got')
    exact ⟨increment_unique increment increment', rfl⟩
  | thunkGet =>
    obtain ⟨t, a, o, closure, rfl, found, payload, _, increment⟩ := step₁
    obtain ⟨t', a', o', closure', same, found', payload', _, increment'⟩ := step₂
    obtain ⟨rfl, rfl⟩ : t = t' ∧ a = a' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨value, -⟩ := Payload.thunk.inj payload'
    obtain rfl := Option.some.inj value
    exact ⟨increment_unique increment increment', rfl⟩
  | replicate =>
    obtain ⟨t, n, v, s₃, rfl, _, _, _, allocated, increment⟩ := step₁
    obtain ⟨t', n', v', s₄, same, _, _, _, allocated', increment'⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ n = n' ∧ v = v' := by simpa using same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (allocated.trans allocated'.symm)
    refine ⟨?_, rfl⟩
    cases increment with
    | taggedChecked => cases increment'; rfl
    | heap lookup =>
      cases increment' with
      | heap lookup' =>
        rw [lookup] at lookup'
        cases lookup'
        rfl
  | posNext =>
    obtain ⟨a, o, _, _, _, bytes, text, n, p, rfl, found, payload, encoded, pos, ne, index, _, rfl,
      rfl⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, n₂, p₂, same, found₂, payload₂, encoded₂, pos₂, ne₂,
      index₂, _, rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : a = a₂ ∧ n = n₂ ∧ p = p₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    obtain rfl : pos = pos₂ := String.Pos.ext (String.Pos.Raw.ext (index.trans index₂.symm))
    exact ⟨rfl, rfl⟩
  | atEnd | internalAtEnd =>
    obtain ⟨a, o, _, _, _, bytes, text, n, rfl, found, payload, encoded, _, rfl, rfl⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, n₂, same, found₂, payload₂, encoded₂, _, rfl,
      rfl⟩ := step₂
    obtain ⟨rfl, rfl⟩ : a = a₂ ∧ n = n₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    exact ⟨rfl, rfl⟩
  | length | internalLength =>
    obtain ⟨a, o, _, _, _, bytes, text, rfl, found, payload, encoded, _, rfl, rfl⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, same, found₂, payload₂, encoded₂, _, rfl,
      rfl⟩ := step₂
    obtain rfl : a = a₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    exact ⟨rfl, rfl⟩
  | rawNextFast | rawGetFast =>
    obtain ⟨a, o, _, _, _, bytes, text, n, p, rfl, found, payload, encoded, _, _, _, rfl,
      rfl⟩ := step₁
    obtain ⟨a₂, o₂, _, _, _, bytes₂, text₂, n₂, p₂, same, found₂, payload₂, encoded₂, _, _, _,
      rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl⟩ : a = a₂ ∧ n = n₂ ∧ p = p₂ := by simpa using same
    rw [found] at found₂
    cases found₂
    rw [payload] at payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    exact ⟨rfl, rfl⟩
  | pop =>
    obtain ⟨t, a, o, n, c, elements, rfl, found, _, payload, _, rfl, rfl⟩ := step₁
    obtain ⟨t', a', o', n', c', elements', same, found', _, payload', _, rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl⟩ : t = t' ∧ a = a' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    exact ⟨rfl, rfl⟩
  | swap =>
    obtain ⟨t, a, o, i, j, p, q, n, c, elements, x, y, rfl, found, _, payload, gotI, gotJ, rfl,
      rfl⟩ := step₁
    obtain ⟨t', a', o', i', j', p', q', n', c', elements', x', y', same, found', _, payload',
      gotI', gotJ', rfl, rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        t = t' ∧ a = a' ∧ i = i' ∧ j = j' ∧ p = p' ∧ q = q' := by
      simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    obtain rfl := Option.some.inj (gotI.symm.trans gotI')
    obtain rfl := Option.some.inj (gotJ.symm.trans gotJ')
    exact ⟨rfl, rfl⟩
  | swapIfInBounds =>
    obtain ⟨t, a, o, i, j, n, c, elements, rfl, found, payload, rfl, branch⟩ := step₁
    obtain ⟨t', a', o', i', j', n', c', elements', same, found', payload', rfl, branch'⟩ := step₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ : t = t' ∧ a = a' ∧ i = i' ∧ j = j' := by simpa using same
    rw [found] at found'
    cases found'
    rw [payload] at payload'
    obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
    rcases branch with ⟨x, y, _, gotI, gotJ, rfl⟩ | ⟨outside, rfl⟩ <;>
      rcases branch' with ⟨x', y', _, gotI', gotJ', rfl⟩ | ⟨outside', rfl⟩
    · obtain rfl := Option.some.inj (gotI.symm.trans gotI')
      obtain rfl := Option.some.inj (gotJ.symm.trans gotJ')
      exact ⟨rfl, rfl⟩
    · rcases outside' with none | none
      · cases gotI.symm.trans none
      · cases gotJ.symm.trans none
    · rcases outside with none | none
      · cases gotI'.symm.trans none
      · cases gotJ'.symm.trans none
    · exact ⟨rfl, rfl⟩
  | memcmp | memcmpLt | memcmpCompare =>
    obtain ⟨a, b, o, o', _, _, _, bytes, _, _, _, bytes', text, text', i, j, n, p, q, rfl, found,
      payload, found', payload', encoded, encoded', _, _, _, _, _, rfl, rfl⟩ := step₁
    obtain ⟨a₂, b₂, o₂, o₂', _, _, _, bytes₂, _, _, _, bytes₂', text₂, text₂', i₂, j₂, n₂, p₂, q₂,
      same, found₂, payload₂, found₂', payload₂', encoded₂, encoded₂', _, _, _, _, _, rfl,
      rfl⟩ := step₂
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        a = a₂ ∧ b = b₂ ∧ i = i₂ ∧ j = j₂ ∧ n = n₂ ∧ p = p₂ ∧ q = q₂ := by simpa using same
    rw [found] at found₂
    rw [found'] at found₂'
    cases found₂
    cases found₂'
    rw [payload] at payload₂
    rw [payload'] at payload₂'
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂
    obtain ⟨-, -, -, rfl⟩ := Payload.string.inj payload₂'
    obtain rfl : text = text₂ := stringRuntimeBytes_inj.mp (encoded.trans encoded₂.symm)
    obtain rfl : text' = text₂' := stringRuntimeBytes_inj.mp (encoded'.trans encoded₂'.symm)
    exact ⟨rfl, rfl⟩

/-- **An empty array represents the empty list**, by every element representation. -/
theorem empty_rep {op : ArrayOp} (empty : op = .mkEmpty ∨ op = .emptyWithCapacity)
    {α : Type} (E : State → α → Value → Prop) {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ArrayRep E s' [] r := by
  have allocated : ∃ c, (s', r) = s.allocate (arrayObject c []) := by
    rcases empty with rfl | rfl <;> obtain ⟨_, c, _, _, allocated⟩ := step <;> exact ⟨c, allocated⟩
  obtain ⟨c, allocated⟩ := allocated
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
  exact ⟨s.next, _, rfl, s.allocate_lookup _, c, [], rfl, rfl, fun _ hx => absurd hx (by simp)⟩

/-- **A push represents the list with the pushed entry last.** If the array argument represents
`xs` by `E`, the pushed value represents `x` by `E`, and the step keeps `E` (every entry an
element represents before the step it represents after it), the result represents
`xs ++ [x]`. -/
theorem push_rep {α : Type} {E : State → α → Value → Prop} {t v r : Value} {a : Address}
    {s s' : State} {xs : List α} {x : α} (step : ArrayOp.push.Step [t, .heap a, v] s s' r)
    (array : ArrayRep E s xs (.heap a)) (element : E s x v)
    (keeps : ∀ {y w}, E s y w → E s' y w) : ArrayRep E s' (xs ++ [x]) r := by
  obtain ⟨t', a', o, v', n, c, elements, same, found, _, payload, _, _, rfl, rfl⟩ := step
  obtain ⟨-, rfl, rfl⟩ : t = t' ∧ a = a' ∧ v = v' := by simpa using same
  obtain ⟨_, o', same', found', c', elements', payload', length, all⟩ := array
  cases same'
  rw [found] at found'
  cases found'
  rw [payload] at payload'
  obtain ⟨rfl, rfl, rfl⟩ := Payload.array.inj payload'
  refine ⟨a, { o with payload := .array (xs.length + 1) c (elements ++ [v]) }, rfl,
    by simp [State.replaceObject, Heap.insert], c, elements ++ [v], by simp, by simp [length],
    fun i hx he => ?_⟩
  by_cases old : i < xs.length
  · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
    exact keeps (all i old (by omega))
  · have last : i = xs.length := by simp at hx; omega
    subst last
    rw [List.getElem_concat_length rfl, List.getElem_concat_length length.symm]
    exact keeps element

/-- **The size of an array represents the length of its list**, by every element
representation: the state is kept and the result is the tagged length, which `NatRep` reads as
the length. -/
theorem size_rep {α : Type} {E : State → α → Value → Prop} {t r : Value} {a : Address}
    {s s' : State} {xs : List α} (step : ArrayOp.size.Step [t, .heap a] s s' r)
    (array : ArrayRep E s xs (.heap a)) : s' = s ∧ NatRep s' xs.length r := by
  obtain ⟨t', a', o, n, c, elements, same, found, payload, small, rfl, rfl⟩ := step
  obtain ⟨-, rfl⟩ : t = t' ∧ a = a' := by simpa using same
  obtain ⟨_, o', same', found', c', elements', payload', -, -⟩ := array
  cases same'
  rw [found] at found'
  cases found'
  rw [payload] at payload'
  obtain ⟨rfl, -, -⟩ := Payload.array.inj payload'
  exact ⟨rfl, .small small⟩

/-- **The size of every array below `2 ^ 63` runs at the source**: on an array that represents
`xs` by any `E`, with `xs.length < 2 ^ 63`, `Array.size` steps to the tagged length and keeps the
state. -/
theorem size_exists {α : Type} {E : State → α → Value → Prop} (t : Value) {s : State}
    {xs : List α} {a : Address} (array : ArrayRep E s xs (.heap a)) (small : xs.length < bound) :
    ArrayOp.size.Step [t, .heap a] s s (.tagged xs.length) := by
  obtain ⟨b, o, same, found, c, elements, payload, -, -⟩ := array
  obtain rfl : a = b := by simpa using same
  exact ⟨t, a, o, xs.length, c, elements, rfl, found, payload, small, rfl, rfl⟩

/-- The element at an index below the size of a valid array object is an object value: the
elements of a valid array object are its `n` object values. -/
theorem element_exists {s : State} (hs : s.WellFormed RuntimeLimits.lean64) {a : Address}
    {o : HeapObject} {n c : Nat} {elements : List Value} (found : s.heap a = some o)
    (payload : o.payload = .array n c elements) {i : Nat} (below : i < n) :
    ∃ r, elements[i]? = some r ∧ r.IsObject := by
  have valid := hs.validObjects a o found
  simp only [HeapObject.Valid, payload] at valid
  obtain ⟨-, -, -, -, length, objects⟩ := valid
  have inside : i < elements.length := by omega
  exact ⟨elements[i], List.getElem?_eq_getElem inside, objects _ (List.getElem_mem inside)⟩

/-- **NON-VACUITY of the step of `getBorrowed`: every read of an element below the size runs at
the source.** In a valid state, on every array object of size `n` and every index `i < n`,
`Array.getInternalBorrowed` steps to the element and keeps the state (`element_exists`). -/
theorem getBorrowed_exists (t p : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements) {i : Nat}
    (below : i < n) :
    ∃ r, ArrayOp.getBorrowed.Step [t, .heap a, .tagged i, p] s s r :=
  let ⟨r, got, object⟩ := element_exists hs found payload below
  ⟨r, t, a, o, n, c, elements, i, p, rfl, found, payload, below, got, object, rfl⟩

/-- **NON-VACUITY of the step of `getBangBorrowed`: every read of an element below the size runs at
the source.** In a valid state, on every default value `d`, every array object of size `n` and every
index `i < n`, `Array.get!InternalBorrowed` steps to the element and keeps the state
(`element_exists`). -/
theorem getBangBorrowed_exists (t d : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements) {i : Nat}
    (below : i < n) :
    ∃ r, ArrayOp.getBangBorrowed.Step [t, d, .heap a, .tagged i] s s r :=
  let ⟨r, got, object⟩ := element_exists hs found payload below
  ⟨r, t, a, o, n, c, elements, i, d, rfl, found, payload, below, got, object, rfl⟩

/-- **NON-VACUITY of the step of `ugetBorrowed`: every read of an element at a `USize` index below
the size runs at the source.** In a valid state, on every array object of size `n` and every
`USize` index `w` with `w.toNat < n`, `Array.ugetBorrowed` steps to the element and keeps the
state (`element_exists`). -/
theorem ugetBorrowed_exists (t p : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements) {w : UInt64}
    (below : w.toNat < n) :
    ∃ r, ArrayOp.ugetBorrowed.Step [t, .heap a, .scalar (.usize w), p] s s r :=
  let ⟨r, got, object⟩ := element_exists hs found payload below
  ⟨r, t, a, o, n, c, elements, w, p, rfl, found, payload, below, got, object, rfl⟩

/-- **Every object value has its increment by one** when its heap object, if any, is in the
heap (`present`): a tagged value by `Increment.taggedChecked`, a heap value by `Increment.heap`
(`Increment.exists_of_heap_isSome`). -/
theorem element_increment_exists {s : State} {value : Value} (object : value.IsObject)
    (present : ∀ b, value = .heap b → (s.heap b).isSome) :
    ∃ s', Increment value 1 true false s s' := by
  cases value with
  | tagged k => exact ⟨s, .taggedChecked k 1 s⟩
  | heap b =>
    obtain ⟨o, found⟩ := Option.isSome_iff_exists.mp (present b rfl)
    exact ⟨_, .heap found⟩
  | scalar _ => simp [Value.IsObject] at object

/-- **NON-VACUITY of the step of `getInternal`: every owned read of an element below the size
runs at the source.** In a valid state, on every array object of size `n` whose heap elements are
in the heap (`present`) and every index `i < n`, `Array.getInternal` steps to the element with its
count raised by one (`element_exists`, `element_increment_exists`). -/
theorem getInternal_exists (t p : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements)
    (present : ∀ b, Value.heap b ∈ elements → (s.heap b).isSome) {i : Nat} (below : i < n) :
    ∃ r s', ArrayOp.getInternal.Step [t, .heap a, .tagged i, p] s s' r :=
  let ⟨r, got, object⟩ := element_exists hs found payload below
  let ⟨s', increment⟩ := element_increment_exists object fun b same =>
    present b (same ▸ List.mem_of_getElem? got)
  ⟨r, s', t, a, o, n, c, elements, i, p, rfl, found, payload, below, got, object, increment⟩

/-- **NON-VACUITY of the step of `getBang`: every owned read of an element below the size with a
default value runs at the source.** `Array.get!Internal` on a default value `d` steps where
`Array.getInternal` does on the other arguments (`getInternal_exists`). -/
theorem getBang_exists (t d : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements)
    (present : ∀ b, Value.heap b ∈ elements → (s.heap b).isSome) {i : Nat} (below : i < n) :
    ∃ r s', ArrayOp.getBang.Step [t, d, .heap a, .tagged i] s s' r :=
  let ⟨r, got, object⟩ := element_exists hs found payload below
  let ⟨s', increment⟩ := element_increment_exists object fun b same =>
    present b (same ▸ List.mem_of_getElem? got)
  ⟨r, s', t, a, o, n, c, elements, i, d, rfl, found, payload, below, got, object, increment⟩

/-- **NON-VACUITY of the step of `thunkGet`: every read of a forced thunk runs at the source.**
In a valid state, on every thunk object whose value `r` is computed and whose heap object, if any,
is in the heap (`present`), `Thunk.get` steps to `r` with its count raised by one: the value of a
valid thunk object is an object (`element_increment_exists`). -/
theorem thunkGet_exists (t : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {r : Value} {closure : Option Value}
    (found : s.heap a = some o) (payload : o.payload = .thunk (some r) closure)
    (present : ∀ b, r = .heap b → (s.heap b).isSome) :
    ∃ s', ArrayOp.thunkGet.Step [t, .heap a] s s' r := by
  have valid := hs.validObjects a o found
  simp only [HeapObject.Valid, payload] at valid
  obtain ⟨-, -, -, object, -⟩ := valid
  obtain ⟨s', increment⟩ := element_increment_exists object present
  exact ⟨s', t, a, o, closure, rfl, found, payload, object, increment⟩

/-- **NON-VACUITY of the step of `uget`: every owned read of an element at a `USize` index below
the size runs at the source.** As `getInternal_exists`, at every `USize` index `w` with
`w.toNat < n`. -/
theorem uget_exists (t p : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements)
    (present : ∀ b, Value.heap b ∈ elements → (s.heap b).isSome) {w : UInt64}
    (below : w.toNat < n) :
    ∃ r s', ArrayOp.uget.Step [t, .heap a, .scalar (.usize w), p] s s' r :=
  let ⟨r, got, object⟩ := element_exists hs found payload below
  let ⟨s', increment⟩ := element_increment_exists object fun b same =>
    present b (same ▸ List.mem_of_getElem? got)
  ⟨r, s', t, a, o, n, c, elements, w, p, rfl, found, payload, below, got, object, increment⟩

/-- **NON-VACUITY of the step of `set`: every in-place write over a scalar element runs at the
source.** In a valid state, on every array object with the single-threaded count one, every index
whose element is a tagged scalar and every object value, `Array.set` steps: the index of an element
of a valid array object is below its size. -/
theorem set_exists (t v p : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (exclusive : o.header.references = .singleThreaded 1)
    (payload : o.payload = .array n c elements) {i k : Nat}
    (old : elements[i]? = some (.tagged k)) (object : v.IsObject) :
    ∃ s' r, ArrayOp.set.Step [t, .heap a, .tagged i, v, p] s s' r := by
  have valid := hs.validObjects a o found
  simp only [HeapObject.Valid, payload] at valid
  obtain ⟨-, -, -, -, length, -⟩ := valid
  have below : i < n := length ▸ (List.getElem?_eq_some_iff.mp old).1
  exact ⟨_, _, t, a, o, i, v, p, n, c, elements, k, rfl, found, exclusive, payload, below, old,
    object, rfl, rfl⟩

/-- **NON-VACUITY of the step of `uset`: every in-place write over a scalar element at a `USize`
index runs at the source.** In a valid state, on every array object with the single-threaded count
one, every `USize` index `w` whose element `w.toNat` is a tagged scalar and every object value,
`Array.uset` steps: the index of an element of a valid array object is below its size. -/
theorem uset_exists (t v p : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (exclusive : o.header.references = .singleThreaded 1)
    (payload : o.payload = .array n c elements) {w : UInt64} {k : Nat}
    (old : elements[w.toNat]? = some (.tagged k)) (object : v.IsObject) :
    ∃ s' r, ArrayOp.uset.Step [t, .heap a, .scalar (.usize w), v, p] s s' r := by
  have valid := hs.validObjects a o found
  simp only [HeapObject.Valid, payload] at valid
  obtain ⟨-, -, -, -, length, -⟩ := valid
  have below : w.toNat < n := length ▸ (List.getElem?_eq_some_iff.mp old).1
  exact ⟨_, _, t, a, o, w, v, p, n, c, elements, k, rfl, found, exclusive, payload, below, old,
    object, rfl, rfl⟩

/-- **NON-VACUITY of the step of `swap`: every in-place exchange of two elements runs at the
source.** In a valid state, on every array object with the single-threaded count one and every two
indices below its size, `Array.swap` steps: the size of a valid array object is the length of its
elements. -/
theorem swap_exists (t p q : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (exclusive : o.header.references = .singleThreaded 1)
    (payload : o.payload = .array n c elements) {i j : Nat} (hi : i < n) (hj : j < n) :
    ∃ s' r, ArrayOp.swap.Step [t, .heap a, .tagged i, .tagged j, p, q] s s' r := by
  have valid := hs.validObjects a o found
  simp only [HeapObject.Valid, payload] at valid
  obtain ⟨-, -, -, -, length, -⟩ := valid
  have hi' : i < elements.length := by omega
  have hj' : j < elements.length := by omega
  exact ⟨_, _, t, a, o, i, j, p, q, n, c, elements, _, _, rfl, found, exclusive, payload,
    List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', rfl, rfl⟩

/-- **NON-VACUITY of the step of `swapIfInBounds`: every call runs at the source on an exclusive
array or at an index without an element.** In a valid state, on every array object and every two
indices such that, when both are below its size, the object has the single-threaded count one,
`Array.swapIfInBounds` steps: in place when both indices are below the size (the size of a valid
array object is the length of its elements), and to the state kept otherwise. -/
theorem swapIfInBounds_exists (t : Value) {s : State} (hs : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n c : Nat} {elements : List Value}
    (found : s.heap a = some o) (payload : o.payload = .array n c elements) {i j : Nat}
    (exclusive : i < n → j < n → o.header.references = .singleThreaded 1) :
    ∃ s' r, ArrayOp.swapIfInBounds.Step [t, .heap a, .tagged i, .tagged j] s s' r := by
  have valid := hs.validObjects a o found
  simp only [HeapObject.Valid, payload] at valid
  obtain ⟨-, -, -, -, length, -⟩ := valid
  by_cases inside : i < n ∧ j < n
  · have hi : i < elements.length := by omega
    have hj : j < elements.length := by omega
    exact ⟨_, _, t, a, o, i, j, n, c, elements, rfl, found, payload, rfl, .inl ⟨_, _,
      exclusive inside.1 inside.2, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, rfl⟩⟩
  · refine ⟨s, _, t, a, o, i, j, n, c, elements, rfl, found, payload, rfl, .inr ⟨?_, rfl⟩⟩
    rcases Nat.lt_or_ge i n with hi | hi
    · exact .inr (List.getElem?_eq_none_iff.mpr (by omega))
    · exact .inl (List.getElem?_eq_none_iff.mpr (by omega))

/-- **NON-VACUITY of the step of `usize`.** On every array object of size `n < 2 ^ 63`,
`Array.usize` steps to the `USize` scalar `n`, the state kept. -/
theorem usize_exists (t : Value) {s : State} {a : Address} {o : HeapObject} {n c : Nat}
    {elements : List Value} (found : s.heap a = some o) (payload : o.payload = .array n c elements)
    (small : n < bound) :
    ArrayOp.usize.Step [t, .heap a] s s (.scalar (.usize (UInt64.ofNat n))) :=
  ⟨t, a, o, n, c, elements, rfl, found, payload, small, rfl, rfl⟩

end ArrayOp

/-! ## Array literals -/

/-- The pushes of `ys`, in order, onto the array `r` from `s`, with the erased type argument `t`:
the steps that an array literal takes after its allocation, ending at `s'` with the array `r'`. -/
inductive Pushes (t : Value) : List Value → State → Value → State → Value → Prop
  | nil {s : State} {r : Value} : Pushes t [] s r s r
  | cons {y : Value} {ys : List Value} {s s₁ s' : State} {r r₁ r' : Value}
      (step : ArrayOp.push.Step [t, r, y] s s₁ r₁) (rest : Pushes t ys s₁ r₁ s' r') :
      Pushes t (y :: ys) s r s' r'

/-- **Pushes into an exclusive array with room.** The pushes of the object values `ys` onto the
exclusive array object `a` holding `xs`, whose capacity leaves room for `ys`, run to the state in
which `a` holds `xs ++ ys`, every other object, the locals and `next` unchanged. -/
theorem pushes_exists (t : Value) {s : State} {a : Address} {o : HeapObject} {c : Nat}
    {xs : List Value} (found : s.heap a = some o)
    (exclusive : o.header.references = .singleThreaded 1)
    (payload : o.payload = .array xs.length c xs) :
    ∀ (ys : List Value), xs.length + ys.length ≤ c → (∀ y ∈ ys, y.IsObject) →
      ∃ s', Pushes t ys s (.heap a) s' (.heap a) ∧
        s'.heap a = some { o with payload := .array (xs ++ ys).length c (xs ++ ys) } ∧
        (∀ b, b ≠ a → s'.heap b = s.heap b) ∧ s'.next = s.next ∧ ∀ x, s'.read x = s.read x
  | [], _, _ => ⟨s, .nil, by rw [List.append_nil, ← payload]; exact found, fun _ _ => rfl, rfl,
      fun _ => rfl⟩
  | y :: ys, room, objects => by
    let o₁ : HeapObject := { o with payload := .array (xs.length + 1) c (xs ++ [y]) }
    have step : ArrayOp.push.Step [t, .heap a, y] s (s.replaceObject a o₁) (.heap a) :=
      ⟨t, a, o, y, xs.length, c, xs, rfl, found, exclusive, payload,
        by simp at room; omega, objects y (by simp), rfl, rfl⟩
    have found₁ : (s.replaceObject a o₁).heap a = some o₁ := by simp [State.replaceObject, Heap.insert]
    obtain ⟨s', rest, final, others, next, reads⟩ :=
      pushes_exists (xs := xs ++ [y]) (c := c) t found₁ exclusive (by simp [o₁]) ys
        (by simp at room ⊢; omega) fun w member => objects w (by simp [member])
    refine ⟨s', .cons step rest, by simpa [o₁] using final, fun b ne => ?_, next, reads⟩
    rw [others b ne]
    simp [State.replaceObject, Heap.insert, ne]

/-- **Every array literal runs at the source.** From every state with the invariant, for every
list `xs` of object values whose object size fits (`CapacityFits xs.length`), the steps of
`#[x₁, …, xₙ]` exist: an empty array of the tagged capacity `xs.length` (`Array.mkEmpty`, as the
compiler emits a literal, or `Array.emptyWithCapacity`) allocates the array at `s.next`, and the
pushes of `xs` fill it. The final state holds `arrayObject xs.length xs` there, which represents
`xs` (`ArrayRep Same`), with every earlier object and the locals unchanged. -/
theorem literal_exists {op : ArrayOp} (empty : op = .mkEmpty ∨ op = .emptyWithCapacity)
    (t : Value) {s : State} (hs : Inv s) {xs : List Value} (objects : ∀ x ∈ xs, x.IsObject)
    (fits : CapacityFits xs.length) :
    ∃ s₁ s', op.Step [t, .tagged xs.length] s s₁ (.heap s.next) ∧
      Pushes t xs s₁ (.heap s.next) s' (.heap s.next) ∧
      s'.heap s.next = some (arrayObject xs.length xs) ∧ ArrayRep Same s' xs (.heap s.next) ∧
      (∀ a o, s.heap a = some o → s'.heap a = some o) ∧ ∀ x, s'.read x = s.read x := by
  let s₁ := (s.allocate (arrayObject xs.length [])).1
  have alloc : op.Step [t, .tagged xs.length] s s₁ (.heap s.next) := by
    rcases empty with rfl | rfl <;> exact ⟨t, xs.length, rfl, fits, rfl⟩
  obtain ⟨s', pushes, final, others, -, reads⟩ :=
    pushes_exists (xs := []) t (s.allocate_lookup (arrayObject xs.length [])) rfl rfl xs
      (by simp) objects
  have object : s'.heap s.next = some (arrayObject xs.length xs) := by
    simpa [arrayObject] using final
  refine ⟨s₁, s', alloc, pushes, object,
    arrayRep_same_iff.mpr ⟨s.next, _, xs.length, rfl, object, rfl⟩, fun a o found => ?_,
    fun x => reads x⟩
  have ne : a ≠ s.next := fun same => Nat.lt_irrefl _ (same ▸ hs a o found)
  rw [others a ne, State.allocate_preserves_lookup s _ a ne]
  exact found

/-- A closed call over the primitives `p` is a closed call over `p` with the `Array` calls. -/
theorem closedCall_withArrayCalls {p : Primitives} {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {enter : (model p).State → (model p).State}
    {leave : (model p).State → (model p).State → (model p).State} {f : Name}
    {vs : List Value} {s s' : State} {r : Value}
    (call : Source.closedCall (rt := model p) P p.call enter leave f vs s s' r) :
    Source.closedCall (rt := model p) P p.withArrayCalls.call enter leave f vs s s' r :=
  Source.closedCall_of_le (fun _ _ _ _ _ => .inl) call

end CertiLean.Source.Model
