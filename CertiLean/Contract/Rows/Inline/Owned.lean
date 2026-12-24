/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Inline.Objects
import CertiLean.Contract.Rows.Inline.ObjectUpdates

/-!
# The claims of the functions that return a part of an object

`Array.uget`, `Array.getInternal`, `Array.get!Internal` and `Thunk.get` return an element of an
array or the value of a thunk and add one to its count, because the caller owns the result.
`Array.get!InternalBorrowed` returns the element without it. The rows here are about the bodies of
the C functions over the contract of `lean_inc`, which the model takes from the runtime library.

* `retains`: `lean_inc` of an object of a tied state leaves a memory of the state after the step.
* `slot`: the word of an element of an array of a tied state.
* `element_updates`: `lean_array_uget`, from both.

The domain is an index in bounds and, for `Thunk.get`, a thunk that has its value. The claims say
nothing of the default value of `get!`, for which the C function prints a message, or of a thunk
whose value is not computed yet.
-/

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime (Increment)
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify
open ObjectBody (Shape defined object unboxed)

local notation "cName" => LP64ClightContext.sourceIdentifier

section Tied

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state finalState : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- **One more reference to an object of a tied state.** `lean_inc` of the word of the object leaves
a memory of the state after the step, and changes only the count of the object. -/
theorem retains {value : CertiLean.Runtime.Value} {v : Value}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : ArrayCall.GatedCountedTie True True True allocation state memory)
    (step : Increment value 1 true false state finalState)
    (related : allocation.ValueRelation value v) :
    ∃ after, Retains memory v after ∧ (∀ block, reserved block → memory.AgreesAt after block) ∧
      AllocationStateRelation ids reserved allocation finalState after ∧
        ArrayCall.GatedCountedTie True True True allocation finalState after := by
  have one : (1 : USize).toNat = 1 := by simp
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    simp
  rw [← one] at step
  have keeps {after : Memory.State} (effect : IncrementTarget allocation value 1 memory after) :
      AllocationStateRelation ids reserved allocation finalState after ∧
        ArrayCall.GatedCountedTie True True True allocation finalState after := by
    rw [ArrayCall.GatedCountedTie.eq_withCounts] at tied ⊢
    exact ⟨relation.increment small step effect,
      tied.1.increment_zero relation small step effect,
      ArrayCall.GatedRouteTie.keepsIncrementZero _ _ relation small step effect tied.2⟩
  cases id step with
  | taggedChecked k =>
    have word := ValueRelation.eq_long_of_tagged
      (show EmbeddedValueRelation allocation.embedding _ _ from related).representation
    exact ⟨memory, ⟨.inl ⟨_, word, taggedWord_mod_two k, rfl⟩, fun _ same => by
      rw [word] at same; cases same⟩, fun _ _ => .refl _ _, keeps rfl⟩
  | @heap o a _ _ _ found =>
    obtain ⟨⟨rc, count, encodes⟩, -, writable⟩ := tied.2 trivial a o found
    obtain ⟨after, effect⟩ :=
      RefCountRuntimeLayer.exists_incrementMemory_of_encodes (n := 1) count encodes writable
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact ⟨after, ⟨.inr ⟨_, rfl, effect⟩, fun _ same => by
        cases same
        exact live_of_found relation tied found⟩,
      (IncrementTarget.preservesReservedBlocks relation.avoidsReserved
        (fun _ same => by cases same; exact relation.heapAddressBelow found)
        (sourceValue := .heap a) effect).agrees, keeps effect⟩

/-- **The word of an element of an array of a tied state.** -/
theorem slot {counts strings thunks : Prop} {a : CertiLean.Runtime.Address}
    {o : CertiLean.Runtime.HeapObject} {n c i : Nat} {elements : List CertiLean.Runtime.Value}
    {value : CertiLean.Runtime.Value}
    (tied : ArrayCall.GatedCountedTie counts strings thunks allocation state memory)
    (found : state.heap a = some o) (payload : o.payload = .array n c elements) (below : i < n)
    (got : elements[i]? = some value) :
    Source.Claim.ArrayFields memory (allocation.embedding a) n c ∧
      ∃ v, memory.load .int64 (allocation.embedding a)
          ((Source.Claim.arrayDataOffset + 8 * i : Nat) : Int) = some v ∧
        allocation.ValueRelation value v := by
  obtain ⟨slots, ⟨fields, length, loads, -, -⟩, related⟩ := tied.1.1 a o n c elements found payload
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp got
  exact ⟨fields, slots[i], loads i (length ▸ below), related i inside (length ▸ below)⟩

/-- The functions that `lean_array_uget` calls. -/
def owning : List (Clight.Ident × Clight.GlobDef) := [Array.core, Array.cast, Inline.inc]

/-- **`lean_array_uget`** at an array of a tied state and the word of an index in bounds. -/
theorem element_updates {code : Code} {program : CheckedProgram} (within : code.In program)
    (callees : owning ⊆ code.callees) (field : Array.dataField ∈ code.fields)
    {runtime : Runtime.Interface} {names : ProjectionHeaderClight.Identifiers}
    (data : DataRuntimeIncludes runtime program names)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (tied : ArrayCall.GatedCountedTie True True True allocation state memory)
    {a : CertiLean.Runtime.Address} {o : CertiLean.Runtime.HeapObject} {n c i : Nat}
    {elements : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value}
    (found : state.heap a = some o) (payload : o.payload = .array n c elements) (below : i < n)
    (got : elements[i]? = some value) (step : Increment value 1 true false state finalState) :
    ∃ after v, (∀ m, (clightModel program runtime).cast v object object m = some v) ∧
      Updates program runtime memory ObjectBody.arrayUget
        [.pointer (allocation.embedding a) Offset.zero, .long (UInt64.ofNat i)] after v ∧
        (∀ block, reserved block → memory.AgreesAt after block) ∧
          AllocationStateRelation ids reserved allocation finalState after ∧
            ArrayCall.GatedCountedTie True True True allocation finalState after ∧
              allocation.ValueRelation value v := by
  obtain ⟨fields, v, load, related⟩ := slot tied found payload below got
  obtain ⟨after, retains, kept, finalRelation, finalTied⟩ := retains relation tied step related
  obtain ⟨-, -, -, le, fits⟩ := fields
  unfold Source.Claim.arrayDataOffset at fits load
  have bound : UInt64.size = 2 ^ 64 := rfl
  have word : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by omega)
  exact ⟨after, v, retains.casts, ObjectBody.arrayUget_updates within.nodup
    (within.callee (callees (.head _))) (within.callee (callees (.tail _ (.tail _ (.head _)))))
    data.refCount retains (ObjectBody.arrayGetCore_reads within.nodup
      (within.callee (callees (.tail _ (.head _)))) (within.offsets _ field)
      (relation.heapBlockValid found) (by rw [word]; omega) (by rw [word]; exact load)
      retains.defined), kept, finalRelation, finalTied, related⟩

end Tied

/-- The value of an `USize`, first among the arguments. -/
theorem usize_argument {allocation : BlockAllocation} {w : UInt64}
    {rest : List CertiLean.Runtime.Value} {values : List Value}
    (related : allocation.ArgumentsRelation (.scalar (.usize w) :: rest) values) :
    ∃ others, values = .long w :: others ∧ allocation.ArgumentsRelation rest others := by
  cases related with
  | cons first rest =>
    obtain ⟨first, -⟩ := first
    cases first
    exact ⟨_, rfl, rest⟩

namespace Array

/-- `lean_array_uget`. -/
def uget : Code where
  symbol := "lean_array_uget"
  function := ObjectBody.arrayUget
  callees := owning
  fields := [dataField]
  dropped := ArrayOp.uget.dropped

/-- `lean_array_fget`. -/
def get : Code where
  symbol := "lean_array_fget"
  function := unboxed "lean_array_uget" ObjectBody.arrayUget
  callees := defined "lean_array_uget" ObjectBody.arrayUget :: unbox :: owning
  fields := [dataField]
  dropped := ArrayOp.getInternal.dropped

/-- `lean_array_get`. -/
def getBang : Code where
  symbol := "lean_array_get"
  function := ObjectBody.arrayGetBang "lean_array_uget" ObjectBody.arrayUget
  callees := defined "lean_array_uget" ObjectBody.arrayUget :: unbox :: Inline.isScalar ::
    sizeWord :: owning
  fields := [dataField, sizeField]
  dropped := ArrayOp.getBangBorrowed.dropped

/-- `lean_array_get_borrowed`. -/
def getBangBorrowed : Code where
  symbol := "lean_array_get_borrowed"
  function := ObjectBody.arrayGetBang "lean_array_get_core" ObjectBody.arrayGetCore
  callees := [core, unbox, Inline.isScalar, sizeWord, cast]
  fields := [dataField, sizeField]
  dropped := ArrayOp.getBangBorrowed.dropped

/-- **`lean_array_uget` implements `Array.uget`.** -/
@[inline_row _root_.Array.uget]
theorem uget_refines : Refines (ArrayOp.table.Step .uget) Objects uget :=
  refines_of_updates objects_keep
    (by
      rintro program runtime ids ghost within data - _ state finalState _ ⟨_, a, o, n, c, elements,
        w, _, rfl, found, payload, below, got, -, step⟩ reserved allocation memory values relation
        tied related -
      obtain ⟨_, rfl, others⟩ := heap_argument related
      obtain ⟨_, rfl, none⟩ := usize_argument others
      cases none
      obtain ⟨after, v, -, updates, rest⟩ := element_updates within (fun _ => id) (.head _) data
        relation tied found payload below got step
      rw [UInt64.ofNat_toNat] at updates
      exact ⟨after, v, updates, rest⟩)
    (by simp [uget])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .scalar (.usize 0), .tagged 0], _, .tagged 0,
        ⟨_, 0, _, _, _, _, 0, _, rfl, rfl, rfl, by decide, rfl, trivial, .taggedChecked ..⟩,
        by passes⟩)

/-- **`lean_array_fget` implements `Array.getInternal`.** -/
@[inline_row _root_.Array.getInternal]
theorem get_refines : Refines (ArrayOp.table.Step .getInternal) Objects get :=
  refines_of_updates objects_keep
    (by
      rintro program runtime ids ghost within data - _ state finalState _ ⟨_, a, o, n, c, elements,
        i, _, rfl, found, payload, below, got, -, step⟩ reserved allocation memory values relation
        tied related -
      obtain ⟨_, rfl, others⟩ := heap_argument related
      obtain ⟨_, rfl, none⟩ := tagged_argument others
      cases none
      obtain ⟨after, v, casts, updates, rest⟩ := element_updates within
        (fun _ member => .tail _ (.tail _ member)) (.head _) data relation tied found payload below
        got step
      exact ⟨after, v, ObjectBody.unboxed_updates within.nodup (within.callee (.head _))
        (within.callee (.tail _ (.head _))) (by decide +kernel) rfl
        (index_small (slot tied found payload below got).1 below) casts updates, rest⟩)
    (by simp [get])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .tagged 0, .tagged 0], _, .tagged 0,
        ⟨_, 0, _, _, _, _, 0, _, rfl, rfl, rfl, by decide, rfl, trivial, .taggedChecked ..⟩,
        by passes⟩)

/-- **`Array.get!` at an index in bounds**: the element, with one more reference. -/
def GetBang : Step := fun arguments state finalState result =>
  ∃ t d a o n c elements i, arguments = [t, d, .heap a, .tagged i] ∧ state.heap a = some o ∧
    o.payload = .array n c elements ∧ i < n ∧ elements[i]? = some result ∧ result.IsObject ∧
    Increment result 1 true false state finalState

/-- These calls are calls of `Array.get!Internal`, whose default element is an argument. -/
theorem GetBang.within : GetBang.Within (.calls @_root_.Array.get!Internal.{0}) := by
  rintro _ state _ result wellFormed ⟨t, d, a, o, n, c, elements, i, rfl, found, payload, below,
    got, -, -⟩
  obtain ⟨-, array⟩ := exists_array wellFormed found payload
  refine ⟨t, _, rfl, ⟨d⟩, _, _, rfl, rfl, elements.toArray, _, _, rfl, array, i, _, _, rfl,
    .inl rfl, rfl, ?_⟩
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp got
  simp [Represents.Returns, _root_.Array.get!Internal, _root_.Array.getD, inside]

/-- The first of three values of type `lean_object *` that the casts keep. -/
theorem canonical_first {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {x : Value} {types : List Clight.CType} {values : List Value}
    (casted : ArgumentsCasted program runtime memory (object :: types) (x :: values)) :
    Scalar.CanonicalFor object x := by
  cases casted with
  | cons first _ => exact ObjectBody.canonical_of_cast first

/-- **`lean_array_get` implements `Array.get!Internal`** at an index in bounds. -/
@[inline_row _root_.Array.get!Internal]
theorem getBang_refines : Refines (.of _ GetBang GetBang.within) Objects getBang :=
  refines_of_updates objects_keep
    (by
      rintro program runtime ids ghost within data - _ state finalState _ ⟨_, d, a, o, n, c,
        elements, i, rfl, found, payload, below, got, -, step⟩ reserved allocation memory values
        relation tied related casted
      obtain ⟨x, _, rfl, others⟩ : ∃ x others, values = x :: others ∧
          allocation.ArgumentsRelation [.heap a, .tagged i] others := by
        cases related with
        | cons _ rest => exact ⟨_, _, rfl, rest⟩
      obtain ⟨_, rfl, index⟩ := heap_argument others
      obtain ⟨_, rfl, none⟩ := tagged_argument index
      cases none
      obtain ⟨after, v, casts, updates, rest⟩ := element_updates within
        (fun _ member => .tail _ (.tail _ (.tail _ (.tail _ member)))) (.head _) data relation tied
        found payload below got step
      have fields := (slot tied found payload below got).1
      exact ⟨after, v, ObjectBody.arrayGetBang_updates within.nodup
        (within.callee (.tail _ (.tail _ (.head _)))) data.isScalar
        (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.tail _ (.head _)))))
        (within.callee (.head _)) (by decide +kernel) rfl (canonical_first casted)
        (index_small fields below) (size_small fields) below
        (Shape.array.word_reads within.nodup
          (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          (within.offsets sizeField (.tail _ (.head _))) (by decide +kernel)
          (relation.heapBlockValid found) fields.2.1) casts updates, rest⟩)
    (by simp [getBang])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .tagged 0, .heap 0, .tagged 0], _, .tagged 0,
        ⟨_, _, 0, _, _, _, _, 0, rfl, rfl, rfl, by decide, rfl, trivial, .taggedChecked ..⟩,
        by passes⟩)

/-- **`lean_array_get_borrowed` implements `Array.get!InternalBorrowed`** at an index in bounds. -/
@[inline_row _root_.Array.get!InternalBorrowed]
theorem getBangBorrowed_refines :
    Refines (ArrayOp.table.Step .getBangBorrowed) Objects getBangBorrowed :=
  refines_array .getBangBorrowed (entry := Contract.arrayGetBangBorrowedEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [1]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, rfl, lookup, -⟩ i inside b at_i
      cases List.mem_singleton.mp inside
      cases at_i
      exact ⟨o, lookup⟩)
    (by
      rintro program runtime ids ghost within data - _ memory _ v valid casted nonempty ⟨default, _,
        rfl, block, n, capacity, i, rfl, fields, below, rfl, load⟩
      have small := index_small fields below
      have few := size_small fields
      have word : (UInt64.ofNat i).toNat = i :=
        UInt64.toNat_ofNat_of_lt' (Nat.lt_trans below few)
      have live := (valid 1 (.head _) block _ rfl).1
      have reads := Shape.array.word_reads (runtime := runtime) within.nodup
        (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (within.offsets sizeField (.tail _ (.head _))) (by decide +kernel) live fields.2.1
      obtain ⟨-, -, -, le, fits⟩ := fields
      unfold Source.Claim.arrayDataOffset at fits load
      have bound : UInt64.size = 2 ^ 64 := rfl
      exact (ObjectBody.arrayGetBang_updates within.nodup
        (within.callee (.tail _ (.tail _ (.head _)))) data.isScalar
        (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.tail _ (.head _)))))
        (within.callee (.head _)) (by decide +kernel) rfl (canonical_first casted) small few below
        reads (ObjectBody.object_casts load nonempty) (ObjectBody.arrayGetCore_reads within.nodup
          (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          (within.offsets _ (.head _)) live (by rw [word]; omega) (by rw [word]; exact load)
          nonempty)).meets)
    (by simp [getBangBorrowed])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .tagged 0, .heap 0, .tagged 0], _, .tagged 0,
        ⟨_, 0, _, _, _, _, 0, _, rfl, rfl, rfl, by decide, rfl, trivial, rfl⟩, by passes⟩)

end Array

namespace Thunk

/-- `lean_thunk_get_own`. -/
def get : Code where
  symbol := "lean_thunk_get_own"
  function := ObjectBody.thunkGetOwn
  callees := [defined "lean_thunk_get" ObjectBody.thunkGet,
    defined "lean_to_thunk" ObjectBody.thunkCast, Inline.inc]
  fields := [{ struct := cName "lean_thunk_object", name := cName "m_value", offset := 8 }]
  dropped := ArrayOp.thunkGet.dropped

/-- **`lean_thunk_get_own` implements `Thunk.get`** at a thunk that has its value. -/
@[inline_row _root_.Thunk.get]
theorem get_refines : Refines (ArrayOp.table.Step .thunkGet) Objects get :=
  refines_of_updates objects_keep
    (by
      rintro program runtime ids ghost within data - _ state finalState _ ⟨_, a, o, closure, rfl,
        found, payload, -, step⟩ reserved allocation memory values relation tied related -
      obtain ⟨_, rfl, none⟩ := heap_argument related
      cases none
      obtain ⟨v, load, value⟩ := (tied.1.2 trivial).2 trivial a o _ closure found payload
      obtain ⟨after, retains, kept, finalRelation, finalTied⟩ := retains relation tied step value
      exact ⟨after, v, ObjectBody.thunkGetOwn_updates within.nodup
        (within.callee (.tail _ (.head _))) (within.callee (.head _))
        (within.callee (.tail _ (.tail _ (.head _)))) data.refCount (within.offsets _ (.head _))
        (relation.heapBlockValid found) load retains, kept, finalRelation, finalTied, value⟩)
    (by simp [get])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 4], _, .tagged 0, ⟨_, 4, _, _, rfl, rfl, rfl, trivial, .taggedChecked ..⟩,
        by passes⟩)

end Thunk

end CertiLean.Tactic.Header.Inline
