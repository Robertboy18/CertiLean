/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.ObjectBodies

public import CertiLean.Contract.Rows.Inline.Contracted
public import CertiLean.Contract.Rows.Inline.ObjectReads
public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.Source.Claim.ByteArrayRead
public import CertiLean.Source.Claim.FloatRead
public import CertiLean.Tactic.Certify.Scalar.ArrayCall

import all Init.Data.FloatArray.Basic

/-!
# The claims of the functions that read scalar arrays

`ByteArray` and `FloatArray` have one object structure and two element types
(`Source.Model.ScalarKind`), so each claim is proved once for both, and for an index or a size that
is a scalar object or a word (`Source.Model.ScalarIndex`). The bodies do what the contracts of the
library say (`Contract.ScalarArray.entry`), which are no longer trusted for them.

* `Scalars kind`: the tie of these calls, the scalar arrays of the state.
* `ScalarArray.size_refines`, `get_refines`, `usize_refines`, and the rows of the externs `size`,
  `get`, `uget` and `usize` of both types.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ByteArrayOp FloatOp ScalarKind ScalarIndex)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open ObjectBody (Shape defined boxed unboxed scalarUget scalarUgetName)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The tie of a call on a scalar array: every array of the kind in the state is one of the
memory. -/
def Scalars (kind : ScalarKind) : Tie :=
  fun _ _ => PayloadTie (ScalarArrayCall.Held kind)

namespace ScalarArray

/-- `lean_to_sarray`. -/
def cast : Clight.Ident × Clight.GlobDef := defined Shape.sarray.castName Shape.sarray.cast

/-- `lean_sarray_size`. -/
def sizeWord : Clight.Ident × Clight.GlobDef :=
  defined "lean_sarray_size" (Shape.sarray.word "m_size")

/-- `lean_sarray_cptr`. -/
def bytes : Clight.Ident × Clight.GlobDef :=
  defined "lean_sarray_cptr" (Shape.sarray.cptr ScalarClight.uint8Type)

/-- The functions that `scalarUget` reaches. -/
def pointers : ScalarKind → List (Clight.Ident × Clight.GlobDef)
  | .byte => [cast, bytes]
  | .float => [cast, bytes, defined "lean_float_array_cptr" ObjectBody.floatData]

/-- The field `m_size`. -/
def sizeField : Field where
  struct := cName Shape.sarray.struct
  name := cName "m_size"
  offset := 8

/-- The field `m_data`. -/
def dataField : Field where
  struct := cName Shape.sarray.struct
  name := cName "m_data"
  offset := 24

/-- `lean_sarray_size`. -/
def usize : Code where
  symbol := "lean_sarray_size"
  function := Shape.sarray.word "m_size"
  callees := [cast]
  fields := [sizeField]
  dropped := [false]

/-- `lean_byte_array_size` and `lean_float_array_size`, which return a scalar object, and
`lean_sarray_size`, which returns a word for either type. -/
def size (kind : ScalarKind) : ScalarIndex → Code
  | .boxed =>
    { symbol := match kind with
        | .byte => "lean_byte_array_size"
        | .float => "lean_float_array_size"
      function := boxed "a" "lean_sarray_size" (Shape.sarray.word "m_size")
      callees := [sizeWord, cast, box]
      fields := [sizeField]
      dropped := [false] }
  | .word => usize

/-- `lean_byte_array_uget` and `lean_float_array_uget` at a word index, `lean_byte_array_fget` and
`lean_float_array_fget` at an index that is a scalar object. -/
def get (kind : ScalarKind) : ScalarIndex → Code
  | .word =>
    { symbol := scalarUgetName kind
      function := scalarUget kind
      callees := pointers kind
      fields := [dataField]
      dropped := [false, false, true] }
  | .boxed =>
    { symbol := match kind with
        | .byte => "lean_byte_array_fget"
        | .float => "lean_float_array_fget"
      function := unboxed (scalarUgetName kind) (scalarUget kind)
      callees := defined (scalarUgetName kind) (scalarUget kind) :: unbox :: pointers kind
      fields := [dataField]
      dropped := [false, false, true] }

open Sample in
/-- The tie of the scalar arrays holds. -/
theorem _root_.CertiLean.Tactic.Header.Inline.Sample.held (kind : ScalarKind) :
    PayloadTie (ScalarArrayCall.Held kind) Sample.allocation Sample.state Sample.memory := by
  have array {a : Nat} (other : ScalarKind)
      (size : memory.load .int64 (block a) 8 = some (.long 1))
      (element : memory.load other.chunk (block a) 24 = some (other.value (other.unpack none))) :
      ScalarArrayCall.Held kind (scalars other).payload memory
        (.pointer (allocation.embedding a) Offset.zero) := by
    intro n c bytes same
    cases kind <;> cases other <;> cases same
    · exact ⟨_, rfl, by decide, size, fun i x at_i => by
        match i, at_i with
        | 0, at_i => cases at_i; exact element⟩
    · exact ⟨_, rfl, by decide, size, fun i x at_i => by
        match i, at_i with
        | 0, at_i => cases at_i; exact element⟩
  exact all (P := fun a o => ScalarArrayCall.Held kind o.payload memory
      (.pointer (allocation.embedding a) Offset.zero)) nofun
    (array (a := 1) .byte (by decide +kernel) (by decide +kernel))
    (array (a := 2) .float (by decide +kernel) (by decide +kernel)) nofun nofun

/-- The block of an object of the state is a block of the memory. -/
theorem valid_of_found {step : Step} {dropped : List Bool}
    (heap : ∀ {arguments state finalState result}, step arguments state finalState result →
      ∃ a o rest, presentBy dropped arguments = .heap a :: rest ∧ state.heap a = some o)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (taken : step arguments state finalState result)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory) :
    ∀ i ∈ [0], ∀ a, (presentBy dropped arguments)[i]? = some (.heap a) →
      memory.validBlock (allocation.embedding a) := by
  obtain ⟨_, o, _, present, found⟩ := heap taken
  intro i inside a at_i
  cases List.mem_singleton.mp inside
  rw [present] at at_i
  cases at_i
  exact relation.heapBlockValid found

/-- **The functions that read the size implement it**, at both types and both forms of the result:
`lean_byte_array_size` and `lean_float_array_size` box it, `lean_sarray_size` returns the word. -/
theorem size_refines (kind : ScalarKind) (form : ScalarIndex) :
    Refines (kind.Size form) (Scalars kind) (size kind form) :=
  refines_of_meets (entries := [Contract.ScalarArray.sizeEntry kind form (size kind form).symbol])
    (List.pairwise_singleton _ _) (.head _)
    (PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees kind))
    (resultType := form.type) (convention := Clight.defaultCallingConvention)
    (fun includes _ _ _ _ step => by
      obtain ⟨_, _, _, _, _, rfl, found, payload, small, rfl, rfl⟩ := step
      cases form <;>
        exact (ScalarArrayCall.size kind _ _ id includes found payload small
          trivial).fundefCallRunAt _ _)
    (known := fun memory block => memory.validBlock block) [0]
    (fun step _ _ _ _ relation _ => valid_of_found (dropped := (size kind form).dropped)
      (fun step => by
        obtain ⟨a, o, _, _, _, rfl, found, -⟩ := step
        exact ⟨a, o, [], by cases form <;> rfl, found⟩) step relation)
    (by
      rintro program runtime ids ghost within data - _ memory _ v valid - - ⟨_, xs, is, rfl,
        ⟨block, rfl, fits, load, -⟩, -, read, rfl⟩
      cases is with
      | cons => exact nomatch read
      | nil =>
        simp only [Contract.ScalarArray.size] at read
        split at read
        · cases read
          have live := valid 0 (.head _) block _ rfl
          cases form with
          | word =>
            exact (Shape.sarray.word_reads within.nodup (within.callee (.head _))
              (within.offsets _ (.head _)) (by decide +kernel) live load).meets
          | boxed =>
            have reads := ObjectBody.boxed_reads (runtime := runtime) (parameter := "a") within.nodup
              (within.callee (.head _)) (within.callee (.tail _ (.tail _ (.head _))))
              (by decide +kernel) (by decide +kernel) rfl
              (Shape.sarray.word_reads within.nodup (within.callee (.tail _ (.head _)))
                (within.offsets _ (.head _)) (by decide +kernel) live load)
            rw [UInt64.toNat_ofNat_of_lt' (ScalarKind.size_lt fits)] at reads
            exact reads.meets
        · cases read)
    (by cases form <;> simp [size, usize])
    (Sample.covers (by cases kind <;> cases form <;> decide +kernel)
      (by cases kind <;> cases form <;> decide +kernel) (Sample.held kind) (by
        cases kind
        · exact ⟨[.heap 1], _, _,
            ⟨1, _, _, _, _, rfl, rfl, rfl, by cases form <;> decide, rfl, rfl⟩,
            by cases form <;> passes⟩
        · exact ⟨[.heap 2], _, _,
            ⟨2, _, _, _, _, rfl, rfl, rfl, by cases form <;> decide, rfl, rfl⟩,
            by cases form <;> passes⟩))

/-- The word index of an element reads it. -/
theorem uget_reads {kind : ScalarKind} {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {xs : List kind.Element} {block : Block} {i : Nat} {x : kind.Element}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (defines : pointers kind ⊆ program.input.definitions)
    (offset : FieldLayout.structFieldOffset program.composites (cName Shape.sarray.struct)
      (cName "m_data") = some (Offset.ofInt 24, .full))
    (valid : memory.validBlock block)
    (holds : kind.rep.holds memory xs (.pointer block Offset.zero)) (at_i : xs[i]? = some x) :
    Reads program runtime memory (scalarUget kind)
      [.pointer block Offset.zero, .long (UInt64.ofNat i)] (kind.value x) := by
  obtain ⟨_, same, fits, -, elements⟩ := holds
  cases same
  have inside : i < xs.length := (List.getElem?_eq_some_iff.mp at_i).1
  have word : (UInt64.ofNat i).toNat = i :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_trans inside (ScalarKind.size_lt fits))
  have below : 24 + kind.offset i < 2 ^ 64 := by
    unfold Source.Claim.arrayDataOffset at fits
    have bound : UInt64.size = 2 ^ 64 := rfl
    cases kind <;> simp only [ScalarKind.offset] at fits ⊢ <;> omega
  exact ObjectBody.scalarUget_reads kind nodup (defines (by cases kind <;> exact .head _))
    (defines (by cases kind <;> exact .tail _ (.head _)))
    (fun float => defines (by subst float; exact .tail _ (.tail _ (.head _)))) offset valid
    (by rw [word]; exact below) (by rw [word]; exact elements i x at_i)

/-- **The functions that read an element implement the indexed read**, at both types and both
forms of an index. -/
theorem get_refines (kind : ScalarKind) (index : ScalarIndex) :
    Refines (kind.Get index) (Scalars kind) (get kind index) :=
  refines_of_meets (entries := [Contract.ScalarArray.entry kind index (get kind index).symbol
      (ObjectBody.element kind) 1 (Contract.ScalarArray.get kind)])
    (List.pairwise_singleton _ _) (.head _)
    (PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees kind))
    (resultType := ObjectBody.element kind) (convention := Clight.defaultCallingConvention)
    (fun includes _ _ _ _ step => by
      obtain ⟨_, _, _, _, _, i, _, x, rfl, found, payload, small, got, rfl, rfl⟩ := step
      cases index <;>
        exact (ScalarArrayCall.get kind _ _ _ (i := i) (x := x) id includes found payload small got
          trivial).fundefCallRunAt _ _)
    (known := fun memory block => memory.validBlock block) [0]
    (fun step _ _ _ _ relation _ => valid_of_found (dropped := (get kind index).dropped)
      (fun step => by
        obtain ⟨a, o, _, _, _, i, _, _, rfl, found, -⟩ := step
        exact ⟨a, o, [index.source i], by cases index <;> rfl, found⟩) step relation)
    (by
      rintro program runtime ids ghost within data - _ memory _ v valid - - ⟨_, xs, is, rfl, holds,
        small, read, rfl⟩
      obtain ⟨block, rfl, -⟩ := id holds
      have live := valid 0 (.head _) block _ rfl
      match is, small, read with
      | [i], small, read =>
        obtain ⟨x, at_i, rfl⟩ := Option.map_eq_some_iff.mp read
        cases index with
        | word =>
          exact (uget_reads within.nodup (fun _ member => within.callee member)
            (within.offsets _ (.head _)) live holds at_i).meets
        | boxed =>
          exact (ObjectBody.unboxed_updates within.nodup (within.callee (.head _))
            (within.callee (.tail _ (.head _))) (by cases kind <;> decide +kernel) rfl
            (small i (.head _)) (ObjectBody.element_casts kind x)
            (uget_reads within.nodup
              (fun _ member => within.callee (.tail _ (.tail _ member)))
              (within.offsets _ (.head _)) live holds at_i)).meets)
    (by cases index <;> simp [get])
    (Sample.covers (by cases kind <;> cases index <;> decide +kernel)
      (by cases kind <;> cases index <;> decide +kernel) (Sample.held kind) (by
        cases kind
        · exact ⟨[.heap 1, index.source 0, .tagged 0], _, _,
            ⟨1, _, _, _, _, 0, _, (0 : UInt8), rfl, rfl, rfl, by cases index <;> decide, rfl, rfl,
              rfl⟩, by cases index <;> passes⟩
        · exact ⟨[.heap 2, index.source 0, .tagged 0], _, _,
            ⟨2, _, _, _, _, 0, _, (0 : UInt64), rfl, rfl, rfl, by cases index <;> decide, rfl, rfl,
              rfl⟩, by cases index <;> passes⟩))

/-- The calls of `usize`: the size, below `2 ^ 63`, as a `USize`. -/
def SizeWord (kind : ScalarKind) : Step := fun arguments state finalState result =>
  ∃ a o n c bytes, arguments = [.heap a] ∧ state.heap a = some o ∧
    o.payload = .scalarArray kind.width n c bytes ∧ n < Source.Model.bound ∧ finalState = state ∧
      result = .scalar (.usize n.toUSize.toUInt64)

/-- **`lean_sarray_size` returns the size of a byte or float array as a word** on the 64-bit
targets, where a `USize` is a word of the source model. -/
theorem usize_refines (numBits : System.Platform.numBits = 64) (kind : ScalarKind) {whole : Step}
    (within : (SizeWord kind).Within whole) :
    Refines (.of whole (SizeWord kind) within) (Scalars kind) usize :=
  have word (n : Nat) : n.toUSize.toUInt64 = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    rw [USize.toNat_toUInt64, UInt64.toNat_ofNat', ← numBits]
    exact USize.toNat_ofNat'
  Refines.mono (code := usize) (size_refines kind .word)
    (by
      rintro _ _ _ _ ⟨a, o, n, c, bytes, same, found, payload, small, kept, rfl⟩
      exact ⟨a, o, n, c, bytes, same, found, payload, Nat.lt_trans small (by decide), kept,
        congrArg (fun word => CertiLean.Runtime.Value.scalar (.usize word)) (word n)⟩)
    (Sample.covers (by decide +kernel) (by decide +kernel) (Sample.held kind) (by
      cases kind
      · exact ⟨[.heap 1], _, _, ⟨1, _, _, _, _, rfl, rfl, rfl, by decide, rfl, rfl⟩, by passes⟩
      · exact ⟨[.heap 2], _, _, ⟨2, _, _, _, _, rfl, rfl, rfl, by decide, rfl, rfl⟩, by passes⟩))

/-! ## The rows -/

/-- **`lean_byte_array_size` implements `ByteArray.size`.** -/
@[inline_row ByteArray.size]
theorem byteSize_refines :
    Refines (ByteArrayOp.table.Step .size) (Scalars .byte) (size .byte .boxed) :=
  size_refines .byte .boxed

/-- **`lean_byte_array_fget` implements `ByteArray.get`.** -/
@[inline_row ByteArray.get]
theorem byteGet_refines :
    Refines (ByteArrayOp.table.Step .get) (Scalars .byte) (get .byte .boxed) :=
  get_refines .byte .boxed

/-- **`lean_byte_array_uget` implements `ByteArray.uget`.** -/
@[inline_row ByteArray.uget]
theorem byteUget_refines :
    Refines (ByteArrayOp.table.Step .uget) (Scalars .byte) (get .byte .word) :=
  get_refines .byte .word

/-- **`lean_float_array_size` implements `FloatArray.size`.** -/
@[inline_row FloatArray.size]
theorem floatSize_refines :
    Refines (FloatOp.table.Step .size) (Scalars .float) (size .float .boxed) :=
  size_refines .float .boxed

/-- **`lean_float_array_fget` implements `FloatArray.get`.** -/
@[inline_row FloatArray.get]
theorem floatGet_refines :
    Refines (FloatOp.table.Step .get) (Scalars .float) (get .float .boxed) :=
  get_refines .float .boxed

/-- **`lean_float_array_uget` implements `FloatArray.uget`.** -/
@[inline_row FloatArray.uget]
theorem floatUget_refines :
    Refines (FloatOp.table.Step .uget) (Scalars .float) (get .float .word) :=
  get_refines .float .word

/-- The calls of `usize` at the bytes are calls of `ByteArray.usize`. -/
theorem byteUsize_within : (SizeWord .byte).Within (.calls ByteArray.usize) := by
  rintro _ _ _ _ wellFormed ⟨a, o, n, c, bytes, rfl, found, payload, -, -, rfl⟩
  obtain ⟨length, array⟩ := exists_scalars .byte wellFormed found payload
  refine ⟨⟨_⟩, _, _, rfl, array, rfl, ?_⟩
  simp [Represents.Returns, Word.source, ByteArray.usize, ByteArray.size, length]
  rfl

/-- **`lean_sarray_size` implements `ByteArray.usize`.** -/
@[inline_row ByteArray.usize]
theorem byteUsize_refines (numBits : System.Platform.numBits = 64) :
    Refines (.of _ (SizeWord .byte) byteUsize_within) (Scalars .byte) usize :=
  usize_refines numBits .byte _

/-- The calls of `usize` at the floats are calls of `FloatArray.usize`. -/
theorem floatUsize_within : (SizeWord .float).Within (.calls FloatArray.usize) := by
  rintro _ _ _ _ wellFormed ⟨a, o, n, c, bytes, rfl, found, payload, -, -, rfl⟩
  obtain ⟨length, array⟩ := exists_scalars .float wellFormed found payload
  refine ⟨⟨_⟩, _, _, rfl, array, rfl, ?_⟩
  simp [Represents.Returns, Word.source, FloatArray.usize, FloatArray.size, length]
  rfl

/-- **`lean_sarray_size` implements `FloatArray.usize`.** -/
@[inline_row FloatArray.usize]
theorem floatUsize_refines (numBits : System.Platform.numBits = 64) :
    Refines (.of _ (SizeWord .float) floatUsize_within) (Scalars .float) usize :=
  usize_refines numBits .float _

end ScalarArray

end CertiLean.Tactic.Header.Inline
