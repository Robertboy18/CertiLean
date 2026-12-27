/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.UpdateBodies

public import CertiLean.Contract.ObjectsTie
public import CertiLean.Contract.Rows.Inline.ObjectUpdates
public import CertiLean.Contract.Rows.Inline.ScalarGet
public import CertiLean.Simulation.Concrete.Heap.SetTag
public import CertiLean.Source.Claim.ScalarPayload

import all Init.Data.FloatArray.Basic

/-!
# The claims of the functions that write into scalar arrays

`set`, `uset` and `set!` of `ByteArray` and `FloatArray` write in place when the array has one
owner. Each claim is proved once for both element types.

* `Written`: the source state after the write. The payload has the bytes of the new list of elements
  (`Source.Model.ScalarKind.bytes`).
* `Owns kind`: the tie of these calls. Besides the scalar arrays of the state (`Scalars kind`) it
  has what an array with one owner needs in the memory: the count 1, and elements that can be
  written.
* `written`: the store of the element leaves a memory with the tie at the state after the write.
* `set_refines`: `set` and `uset`, at an index in bounds of an array with one owner.
* `setOrKeep_refines`: `set!` at an array of fewer than `2 ^ 63` elements and every natural number.
  In bounds the array has one owner. Out of bounds it can have any count, and the result is the
  array.

The claims say nothing of a write in bounds into an array with more than one owner, which the C
functions copy first.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (arrayDataOffset)
open CertiLean.Source.Model (ScalarKind ScalarIndex)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open ObjectBody (Shape defined Owned scalarUset scalarUsetName scalarValue)

namespace ScalarArray

/-! ## The source steps -/

/-- The state after the write of `x` at the index `i` of the scalar array at `a`, which has one
owner and `n` elements. The elements after it are those of Lean's `ByteArray.set` and
`FloatArray.set` (`ScalarKind.byte_set` and `ScalarKind.float_set`). -/
def Written (kind : ScalarKind) (state : CertiLean.Runtime.State) (a : CertiLean.Runtime.Address)
    (n i : Nat) (x : kind.Element) (finalState : CertiLean.Runtime.State) : Prop :=
  ∃ o c bytes, state.heap a = some o ∧ o.header.references = .singleThreaded 1 ∧
    o.payload = .scalarArray kind.width n c bytes ∧ i < n ∧
      finalState = state.replaceObject a { o with
        payload := .scalarArray kind.width n c (kind.bytes ((kind.elements bytes).set i x)) }

/-- Before and after the write the object stands for an array of Lean and the array with the new
element. -/
theorem Written.holds {kind : ScalarKind} {state finalState : CertiLean.Runtime.State}
    {a : CertiLean.Runtime.Address} {n i : Nat} {x : kind.Element}
    (wellFormed : CertiLean.Runtime.State.WellFormed CertiLean.RuntimeLimits.lean64 state)
    (written : Written kind state a n i x finalState) :
    ∃ xs : Array kind.LeanElement, PointsTo state (.heap a) (Scalars.Holds kind xs) ∧
      ∃ below : i < xs.size,
        PointsTo finalState (.heap a) (Scalars.Holds kind (xs.set i (kind.read x) below)) := by
  obtain ⟨o, c, bytes, found, -, payload, below, rfl⟩ := written
  obtain ⟨length, array⟩ := exists_scalars kind wellFormed found payload
  refine ⟨_, array, by simpa [length] using below,
    .of_replace ⟨c, kind.bytes ((kind.elements bytes).set i x), ?_, ?_⟩⟩
  · simp [length]
  · simp [ScalarKind.elements_bytes, List.map_set]

/-- The first number that is no index of a call: a natural number at `2 ^ 63` is no tagged object,
and an index of `uset` is a `USize`. -/
def indices : ScalarIndex → Nat
  | .boxed => Source.Model.bound
  | .word => USize.size

theorem indices_pos : (index : ScalarIndex) → 0 < indices index
  | .boxed => by decide
  | .word => USize.size_pos

/-- The word of an index of `uset` is a `USize`. -/
theorem exists_usize {i : Nat} (below : i < indices .word) :
    ∃ j : USize, j.toNat = i ∧ ScalarIndex.word.source i = Word.source j := by
  refine ⟨.ofNat i, USize.toNat_ofNat_of_lt' below, ?_⟩
  refine congrArg (fun w => CertiLean.Runtime.Value.scalar (.usize w)) (UInt64.toNat_inj.mp ?_)
  show _ = (USize.ofNat i).toUInt64.toNat
  rw [USize.toNat_toUInt64, USize.toNat_ofNat_of_lt' below,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le below USize.size_le)]

/-- The calls of `set` and `uset`: a write in bounds. The last argument stands for the proof. -/
def Set (kind : ScalarKind) (index : ScalarIndex) : Step := fun arguments state finalState
    result =>
  ∃ a n i x p, arguments = [.heap a, index.source i, .scalar (kind.scalar x), p] ∧
    i < indices index ∧ Written kind state a n i x finalState ∧ result = .heap a

/-- The calls of the externs `set` and `uset`. -/
def setCalls : ScalarKind × ScalarIndex → Step
  | (.byte, .boxed) => .calls @ByteArray.set
  | (.byte, .word) => .calls @ByteArray.uset
  | (.float, .boxed) => .calls @FloatArray.set
  | (.float, .word) => .calls @FloatArray.uset

/-- These calls are calls of `ByteArray.set`, `ByteArray.uset`, `FloatArray.set` and
`FloatArray.uset`. -/
theorem Set.within (which : ScalarKind × ScalarIndex) :
    (Set which.1 which.2).Within (setCalls which) := by
  obtain ⟨kind, index⟩ := which
  rintro _ _ _ _ wellFormed ⟨a, n, i, x, p, rfl, small, written, rfl⟩
  obtain ⟨xs, before, below, after⟩ := written.holds wellFormed
  cases index with
  | boxed =>
    cases kind with
    | byte => exact ⟨⟨xs⟩, _, _, rfl, before, i, _, _, rfl, .inl rfl, x, _, _, rfl, rfl, below, p,
        _, rfl, rfl, after⟩
    | float => exact ⟨⟨xs⟩, _, _, rfl, before, i, _, _, rfl, .inl rfl, .ofBits x, _, _, rfl,
        ⟨_, rfl, rfl⟩, below, p, _, rfl, rfl, after⟩
  | word =>
    obtain ⟨j, rfl, word⟩ := exists_usize small
    cases kind with
    | byte => exact ⟨⟨xs⟩, _, _, rfl, before, j, _, _, rfl, word, x, _, _, rfl, rfl, below, p, _,
        rfl, rfl, after⟩
    | float => exact ⟨⟨xs⟩, _, _, rfl, before, j, _, _, rfl, word, .ofBits x, _, _, rfl,
        ⟨_, rfl, rfl⟩, below, p, _, rfl, rfl, after⟩

/-- The calls of `set!`: a write in bounds, and an index out of bounds, which keeps the array. -/
def SetOrKeep (kind : ScalarKind) : Step := fun arguments state finalState result =>
  ∃ a n i index x, arguments = [.heap a, index, .scalar (kind.scalar x)] ∧
    n < Source.Model.bound ∧ Source.Model.NatRep state i index ∧
      (Written kind state a n i x finalState ∨
        ∃ o c bytes, state.heap a = some o ∧ o.payload = .scalarArray kind.width n c bytes ∧
          n ≤ i ∧ finalState = state) ∧ result = .heap a

/-- The calls of the externs `set!`. -/
def setOrKeepCalls : ScalarKind → Step
  | .byte => .calls ByteArray.set!
  | .float => .calls FloatArray.set!

/-- These calls are calls of `ByteArray.set!` and `FloatArray.set!`. -/
theorem SetOrKeep.within (kind : ScalarKind) : (SetOrKeep kind).Within (setOrKeepCalls kind) := by
  rintro _ state finalState _ wellFormed ⟨a, n, i, index, x, rfl, -, represents, step, rfl⟩
  have arrays : ∃ xs : Array kind.LeanElement, PointsTo state (.heap a) (Scalars.Holds kind xs) ∧
      PointsTo finalState (.heap a)
        (Scalars.Holds kind (xs.setIfInBounds i (kind.read x))) := by
    obtain written | ⟨o, c, bytes, found, payload, above, rfl⟩ := step
    · obtain ⟨xs, before, below, after⟩ := written.holds wellFormed
      exact ⟨xs, before, by rw [Array.setIfInBounds, dite_eq_left below]; exact after⟩
    · obtain ⟨length, array⟩ := exists_scalars kind wellFormed found payload
      refine ⟨_, array, ?_⟩
      rw [Array.setIfInBounds, dite_eq_right (by simpa [length] using above)]
      exact array
  obtain ⟨xs, before, after⟩ := arrays
  cases kind with
  | byte => exact ⟨⟨xs⟩, _, _, rfl, before, i, _, _, rfl, .inr represents, x, _, _, rfl, rfl, rfl,
      after⟩
  | float => exact ⟨⟨xs⟩, _, _, rfl, before, i, _, _, rfl, .inr represents, .ofBits x, _, _, rfl,
      ⟨_, rfl, rfl⟩, rfl, after⟩

/-! ## The tie -/

/-- What a scalar array with one owner has in its block: the count 1, and elements that can be
written. -/
def Writable (kind : ScalarKind) (object : CertiLean.Runtime.HeapObject) (memory : Memory.State)
    (block : Block) : Prop :=
  ∀ n c bytes, object.payload = .scalarArray kind.width n c bytes →
    object.header.references = .singleThreaded 1 →
      memory.load .int32 block 0 = some (.int 1) ∧
        ∀ i < n, memory.validAccess kind.chunk block (Int.ofNat (arrayDataOffset + kind.offset i))
          .writable = true

/-- It depends on the block alone. -/
theorem Writable.stable (kind : ScalarKind) : ObjectsTie.Stable (Writable kind) := by
  intro object memory later block held same n c bytes payload one
  obtain ⟨count, elements⟩ := held n c bytes payload one
  exact ⟨by rw [← same.load]; exact count, fun i below => by
    rw [← same.validAccess]; exact elements i below⟩

/-- Every scalar array of the kind in the state is one of the memory, and those with one owner have
the count 1 there and can be written. -/
def Owns (kind : ScalarKind) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop :=
  PayloadTie (ScalarArrayCall.Held kind) allocation state memory ∧
    ObjectsTie (Writable kind) allocation state memory

/-- Memory that a call uses for itself does not change it. -/
theorem Owns.keeps (kind : ScalarKind) : KeepsPreserveTarget (Owns kind) :=
  fun relation extension preserved tie =>
    ⟨PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees kind) relation extension preserved
      tie.1, ObjectsTie.preserveTarget (Writable.stable kind) relation tie.2 preserved extension⟩

/-- The tie of the writes. -/
def Writes (kind : ScalarKind) : Tie := fun _ _ => Owns kind

open Sample in
/-- The tie of the writes into scalar arrays holds. -/
theorem _root_.CertiLean.Tactic.Header.Inline.Sample.writes (kind : ScalarKind) :
    Writes kind Sample.ghost Sample.allocation Sample.allocation Sample.state Sample.memory := by
  refine ⟨held kind, ?_⟩
  have array {a : Nat} (other : ScalarKind)
      (count : memory.load .int32 (block a) 0 = some (.int 1))
      (element : memory.validAccess other.chunk (block a) 24 .writable = true) :
      ScalarArray.Writable kind (scalars other) memory (allocation.embedding a) := by
    intro n c bytes same _
    cases kind <;> cases other <;> cases same
    all_goals
      refine ⟨count, fun i below => ?_⟩
      match i, below with
      | 0, _ => exact element
  exact all (P := fun a o => ScalarArray.Writable kind o memory (allocation.embedding a)) nofun
    (array (a := 1) .byte (by decide +kernel) (by decide +kernel))
    (array (a := 2) .float (by decide +kernel) (by decide +kernel)) nofun nofun

/-- The byte offsets of two elements of a scalar array are apart. -/
theorem apart (kind : ScalarKind) {i j : Nat} (different : j ≠ i) :
    Int.ofNat (arrayDataOffset + kind.offset i) + Int.ofNat (Memory.chunkSize kind.chunk) ≤
        Int.ofNat (arrayDataOffset + kind.offset j) ∨
      Int.ofNat (arrayDataOffset + kind.offset j) + Int.ofNat (Memory.chunkSize kind.chunk) ≤
        Int.ofNat (arrayDataOffset + kind.offset i) := by
  cases kind <;> simp only [ScalarKind.offset, Memory.chunkSize, Int.ofNat_eq_natCast] <;> omega

/-- **The store of an element represents the write.** -/
theorem written {kind : ScalarKind} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {state finalState : CertiLean.Runtime.State} {memory after : Memory.State}
    {a : CertiLean.Runtime.Address} {n i : Nat} {x : kind.Element}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : Owns kind allocation state memory)
    (step : Written kind state a n i x finalState)
    (writes : memory.store kind.chunk (allocation.embedding a)
      (Int.ofNat (arrayDataOffset + kind.offset i)) (kind.value x) = some after) :
    AllocationStateRelation ids reserved allocation finalState after ∧
      Owns kind allocation finalState after := by
  obtain ⟨o, c, bytes, found, one, payload, below, rfl⟩ := step
  have valid := relation.sourceWellFormed.validObjects a o found
  have wide := valid
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at wide
  obtain ⟨live, tag, marked, width, room, size⟩ := wide
  have length := ScalarKind.length size
  have other : ∀ block, block ≠ allocation.embedding a → memory.AgreesAt after block :=
    fun _ different => Memory.State.store_agreesAt_of_ne different writes
  have before {chunk : Clight.MemoryChunk} {offset : Int}
      (low : offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24) :
      after.load chunk (allocation.embedding a) offset =
        memory.load chunk (allocation.embedding a) offset :=
    Memory.State.load_store_other_same_block writes (.inr (by
      unfold arrayDataOffset; simp only [Int.ofNat_eq_natCast] at low ⊢; omega))
  refine ⟨relation.replaceObject_store
    (state.replaceObject_wellFormed a o _ relation.sourceWellFormed found (by
      rw [CertiLean.Runtime.HeapObject.Valid]
      exact ⟨live, tag, marked, width, room, by
        rw [ScalarKind.bytes_length, List.length_set, length]⟩)) found writes
      (fun _ _ _ same => by cases same),
    PayloadTie.replaceObject (ScalarArrayCall.held_agrees kind) tie.1 relation found ?_ other,
    ObjectsTie.replace (Writable.stable kind) tie.2 relation found other ?_⟩
  · intro n' c' bytes' same
    cases same
    obtain ⟨_, same, fits, sized, elements⟩ := tie.1 a o found n c bytes payload
    cases same
    rw [ScalarKind.elements_bytes]
    refine ⟨_, rfl, by rw [List.length_set]; exact fits, ?_, fun j y at_j => ?_⟩
    · rw [List.length_set, before (by decide)]
      exact sized
    · by_cases different : j = i
      · subst different
        rw [List.getElem?_set_self (by omega)] at at_j
        cases at_j
        rw [Memory.State.load_store_same writes]
        cases kind with
        | byte => exact congrArg some (Memory.decode_encode_of_canonical
            (type := ScalarClight.uint8Type) rfl (Contract.cast_uint8 x))
        | float => exact congrArg some (Memory.decode_encode_of_canonical
            (type := ScalarClight.float64Type) rfl trivial)
      · rw [List.getElem?_set_ne (Ne.symm different)] at at_j
        rw [Memory.State.load_store_other_same_block writes (apart kind different)]
        exact elements j y at_j
  · intro n' c' bytes' same _
    cases same
    obtain ⟨count, access⟩ := tie.2 a o found n c bytes payload one
    exact ⟨(before (by decide)).trans count, fun j inside => by
      rw [Memory.State.validAccess_store writes]; exact access j inside⟩

/-! ## The rows -/

/-- The functions that the writes call. -/
def writing (kind : ScalarKind) : List (Clight.Ident × Clight.GlobDef) :=
  defined Shape.sarray.exclusiveName Shape.sarray.ensureExclusive ::
    (pointers kind ++ Inline.isExclusive)

/-- `lean_byte_array_uset` and `lean_float_array_uset` at a word index, `lean_byte_array_fset` and
`lean_float_array_fset` at an index that is a scalar object. -/
def set (kind : ScalarKind) : ScalarIndex → Code
  | .word =>
    { symbol := scalarUsetName kind
      function := scalarUset kind
      callees := writing kind
      fields := [dataField, countField]
      dropped := [false, false, false, true] }
  | .boxed =>
    { symbol := match kind with
        | .byte => "lean_byte_array_fset"
        | .float => "lean_float_array_fset"
      function := ObjectBody.fset (scalarUsetName kind) (scalarValue kind)
        (ObjectBody.element kind) (scalarUset kind)
      callees := defined (scalarUsetName kind) (scalarUset kind) :: unbox :: writing kind
      fields := [dataField, countField]
      dropped := [false, false, false, true] }

/-- `lean_byte_array_set` and `lean_float_array_set`. -/
def setOrKeep (kind : ScalarKind) : Code where
  symbol := match kind with
    | .byte => "lean_byte_array_set"
    | .float => "lean_float_array_set"
  function := ObjectBody.scalarSet kind
  callees := defined (scalarUsetName kind) (scalarUset kind) :: unbox :: Inline.isScalar ::
    sizeWord :: writing kind
  fields := [dataField, countField, sizeField]

/-- **The write of an element at a word index** in a program with the functions and the fields of
the writes: at the memory of a state before the step, it leaves a memory of the state after it. -/
theorem uset_updates {kind : ScalarKind} {code : Code} {program : CheckedProgram}
    (within : code.In program) (callees : writing kind ⊆ code.callees)
    (data : dataField ∈ code.fields) (count : countField ∈ code.fields)
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop}
    {allocation : BlockAllocation} {state finalState : CertiLean.Runtime.State}
    {memory : Memory.State} {a : CertiLean.Runtime.Address} {n i : Nat} {x : kind.Element}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tie : Owns kind allocation state memory)
    (step : Written kind state a n i x finalState) :
    ∃ after, Updates program runtime memory (scalarUset kind)
        [.pointer (allocation.embedding a) Offset.zero, .long (UInt64.ofNat i), kind.value x] after
        (.pointer (allocation.embedding a) Offset.zero) ∧
      (∀ block, reserved block → memory.AgreesAt after block) ∧
        AllocationStateRelation ids reserved allocation finalState after ∧
          Owns kind allocation finalState after := by
  obtain ⟨o, c, bytes, found, one, payload, below, -⟩ := id step
  have wide := relation.sourceWellFormed.validObjects a o found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at wide
  have length := ScalarKind.length wide.2.2.2.2.2
  obtain ⟨_, -, fits, -, -⟩ := tie.1 a o found n c bytes payload
  rw [length] at fits
  obtain ⟨loaded, access⟩ := tie.2 a o found n c bytes payload one
  obtain ⟨after, writes⟩ := memory.store_exists_of_validAccess _ _ _ (kind.value x) (access i below)
  have word : (UInt64.ofNat i).toNat = i :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans below (ScalarKind.size_lt fits))
  have inside : 24 + kind.offset i < 2 ^ 64 := by
    unfold arrayDataOffset at fits
    have bound : UInt64.size = 2 ^ 64 := rfl
    cases kind <;> simp only [ScalarKind.offset] at fits ⊢ <;> omega
  have callee {definition : Clight.Ident × Clight.GlobDef} (member : definition ∈ pointers kind) :
      definition ∈ program.input.definitions :=
    within.callee (callees (.tail _ (List.mem_append_left _ member)))
  exact ⟨after, ObjectBody.scalarUset_updates kind
    { nodup := within.nodup
      exclusive := fun _ member =>
        within.callee (callees (.tail _ (List.mem_append_right _ member)))
      ensures := within.callee (callees (.head _))
      offset := within.offsets _ count
      valid := relation.heapBlockValid found
      one := loaded }
    (callee (by cases kind <;> exact .head _)) (callee (by cases kind <;> exact .tail _ (.head _)))
    (fun float => callee (by subst float; exact .tail _ (.tail _ (.head _))))
    (within.offsets _ data) (by rw [word]; exact inside) (by rw [word]; exact writes),
    fun block inside => Memory.State.store_agreesAt_of_ne
      (fun same => relation.heapBlock_not_reserved found (by rw [← same]; exact inside)) writes,
    written relation tie step writes⟩

/-- The values of an array, an index and an element. -/
theorem written_values {kind : ScalarKind} {allocation : BlockAllocation}
    {a : CertiLean.Runtime.Address} {index : CertiLean.Runtime.Value} {x : kind.Element}
    {values : List Value}
    (related : allocation.ArgumentsRelation [.heap a, index, .scalar (kind.scalar x)] values) :
    ∃ i, values = [.pointer (allocation.embedding a) Offset.zero, i, kind.value x] ∧
      allocation.ValueRelation index i ∧
        allocation.ValueRelation (.heap a) (.pointer (allocation.embedding a) Offset.zero) := by
  cases related with
  | cons first rest =>
    cases rest with
    | cons second rest =>
      cases rest with
      | cons third rest =>
        cases rest
        obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp first
        obtain ⟨third, -⟩ := third
        exact ⟨_, by cases kind <;> cases third <;> rfl, second, first⟩

/-- **`set` and `uset` of both types implement the write in bounds.** -/
theorem set_refines (kind : ScalarKind) (index : ScalarIndex) :
    Refines (Set kind index) (Writes kind) (set kind index) :=
  refines_of_updates (Owns.keeps kind)
    (by
      rintro program runtime ids ghost within - - _ state finalState _ ⟨a, n, i, x, p, rfl, small,
        step, rfl⟩ reserved allocation memory values relation tie related -
      obtain ⟨j, rfl, at_i, pointer⟩ := written_values (index := index.source i)
        (by cases index <;> exact related)
      cases index with
      | word =>
        obtain ⟨at_i, -⟩ := at_i
        cases at_i
        obtain ⟨after, updates, kept, relation, tie⟩ := uset_updates (runtime := runtime) within
          (fun _ member => member) (.head _) (.tail _ (.head _)) relation tie step
        exact ⟨after, _, updates, kept, relation, tie, pointer⟩
      | boxed =>
        obtain ⟨at_i, -⟩ := at_i
        cases at_i
        obtain ⟨after, updates, kept, relation, tie⟩ := uset_updates (runtime := runtime) within
          (fun _ member => .tail _ (.tail _ member)) (.head _) (.tail _ (.head _)) relation tie step
        exact ⟨after, _, ObjectBody.fset_updates within.nodup (within.callee (.head _))
          (within.callee (.tail _ (.head _))) (by cases kind <;> decide +kernel)
          (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel)
          (by cases kind <;> rfl) (by cases kind <;> rfl) (ObjectBody.element_same kind) small
          (ObjectBody.element_casts kind x) updates, kept, relation, tie, pointer⟩)
    (by cases index <;> simp [set])
    (Sample.covers (by cases kind <;> cases index <;> decide +kernel)
      (by cases kind <;> cases index <;> decide +kernel) (Sample.writes kind) (by
        cases kind
        · exact ⟨[.heap 1, index.source 0, .scalar (.uint8 0), .tagged 0], _, _,
            ⟨1, _, 0, (0 : UInt8), .tagged 0, rfl, indices_pos index,
              ⟨_, _, _, rfl, rfl, rfl, by decide, rfl⟩, rfl⟩, by cases index <;> passes⟩
        · exact ⟨[.heap 2, index.source 0, .scalar (.floatBits 0), .tagged 0], _, _,
            ⟨2, _, 0, (0 : UInt64), .tagged 0, rfl, indices_pos index,
              ⟨_, _, _, rfl, rfl, rfl, by decide, rfl⟩, rfl⟩, by cases index <;> passes⟩))

/-- Both types and both forms of an index. -/
def setRows : List (ScalarKind × ScalarIndex) :=
  [(.byte, .boxed), (.byte, .word), (.float, .boxed), (.float, .word)]

/-- The externs of `set` and `uset`. -/
def setName : ScalarKind × ScalarIndex → Lean.Name
  | (.byte, .boxed) => ``ByteArray.set
  | (.byte, .word) => ``ByteArray.uset
  | (.float, .boxed) => ``FloatArray.set
  | (.float, .word) => ``FloatArray.uset

/-- **`lean_byte_array_fset`, `lean_byte_array_uset`, `lean_float_array_fset` and
`lean_float_array_uset` implement `set` and `uset`.** -/
@[inline_family setRows setName]
theorem setRow_refines (which : ScalarKind × ScalarIndex) :
    Refines (.of (setCalls which) (Set which.1 which.2) (Set.within which)) (Writes which.1)
      (set which.1 which.2) :=
  set_refines which.1 which.2

/-- The externs of `set!`. -/
def setOrKeepName : ScalarKind → Lean.Name
  | .byte => ``ByteArray.set!
  | .float => ``FloatArray.set!

/-- **`lean_byte_array_set` and `lean_float_array_set` implement `set!`.** -/
@[inline_family ScalarGet.all setOrKeepName]
theorem setOrKeep_refines (kind : ScalarKind) :
    Refines (.of (setOrKeepCalls kind) (SetOrKeep kind) (SetOrKeep.within kind)) (Writes kind)
      (setOrKeep kind) :=
  refines_of_updates (Owns.keeps kind)
    (by
      rintro program runtime ids ghost within data - _ state finalState _ ⟨a, n, i, index, x, rfl,
        few, represents, step, rfl⟩ reserved allocation memory values relation tie related -
      obtain ⟨j, rfl, at_i, pointer⟩ := written_values related
      have inner {definition : Clight.Ident × Clight.GlobDef} (member : definition ∈ writing kind) :
          definition ∈ (setOrKeep kind).callees := .tail _ (.tail _ (.tail _ (.tail _ member)))
      have scalars := within.callee (.tail _ (.tail _ (.head _)))
      have length {o : CertiLean.Runtime.HeapObject} {c : Nat} {bytes : List UInt8}
          (found : state.heap a = some o)
          (payload : o.payload = .scalarArray kind.width n c bytes) :
          Reads program runtime memory (Shape.sarray.word "m_size")
            [.pointer (allocation.embedding a) Offset.zero] (.long (UInt64.ofNat n)) := by
        obtain ⟨_, same, _, load, _⟩ := tie.1 a o found n c bytes payload
        cases same
        have valid := relation.sourceWellFormed.validObjects a o found
        rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
        rw [ScalarKind.length valid.2.2.2.2.2] at load
        exact Shape.sarray.word_reads within.nodup
          (within.callee (inner (.tail _ (by cases kind <;> exact .head _))))
          (within.offsets _ (.tail _ (.tail _ (.head _)))) (by decide +kernel)
          (relation.heapBlockValid found) load
      have sets {final : Memory.State} := ObjectBody.scalarSet_updates (runtime := runtime)
        (memory := memory) (block := allocation.embedding a) (i := i) (n := n) (x := x)
        (final := final) kind within.nodup scalars data.isScalar
        (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.tail _ (.head _)))))
        (within.callee (.head _))
      rcases represents with ⟨small, rfl⟩ | ⟨large, b, big, rfl, -, -⟩
      · obtain ⟨at_i, -⟩ := at_i
        cases at_i
        rcases step with step | ⟨o, c, bytes, found, payload, past, rfl⟩
        · obtain ⟨o, c, bytes, found, -, payload, below, -⟩ := id step
          obtain ⟨after, updates, kept, relation, tie⟩ := uset_updates (runtime := runtime) within
            (fun _ => inner) (.head _) (.tail _ (.head _)) relation tie step
          exact ⟨after, _, sets small (Nat.lt_trans few (by decide)) (length found payload)
            (fun past => absurd below (Nat.not_lt.mpr past)) fun _ => updates, kept, relation, tie,
            pointer⟩
        · exact ⟨memory, _, sets small (Nat.lt_trans few (by decide)) (length found payload)
            (fun _ => rfl) fun below => absurd below (Nat.not_lt.mpr past), fun _ _ => .refl _ _,
            relation, tie, pointer⟩
      · obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp at_i
        rcases step with ⟨_, _, _, _, _, _, below, _⟩ | ⟨o, c, bytes, found, payload, past, rfl⟩
        · omega
        · exact ⟨memory, _, ObjectBody.scalarSet_reads kind within.nodup scalars data.isScalar,
            fun _ _ => .refl _ _, relation, tie, pointer⟩)
    (by simp [setOrKeep])
    (Sample.covers (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel)
      (Sample.writes kind) (by
        cases kind
        · exact ⟨[.heap 1, .tagged 0, .scalar (.uint8 0)], _, _,
            ⟨1, _, 0, _, (0 : UInt8), rfl, by decide, Sample.natZero,
              .inl ⟨_, _, _, rfl, rfl, rfl, by decide, rfl⟩, rfl⟩, by passes⟩
        · exact ⟨[.heap 2, .tagged 0, .scalar (.floatBits 0)], _, _,
            ⟨2, _, 0, _, (0 : UInt64), rfl, by decide, Sample.natZero,
              .inl ⟨_, _, _, rfl, rfl, rfl, by decide, rfl⟩, rfl⟩, by passes⟩))

end ScalarArray

end CertiLean.Tactic.Header.Inline
