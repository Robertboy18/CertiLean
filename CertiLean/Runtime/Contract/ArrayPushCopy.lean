/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.ArrayCopy

/-!
# The copying branches of `lean_array_push`

The code of Lean 4.37 (`object.cpp:2862-2878`), without its assertions:

    extern "C" LEAN_EXPORT object * lean_array_push(obj_arg a, obj_arg v) {
        object * r;
        if (lean_is_exclusive(a)) {
            if (lean_array_capacity(a) > lean_array_size(a))
                r = a;
            else
                r = lean_copy_expand_array(a, true);
        } else {
            r = lean_copy_expand_array_nonlinear(a,
                  lean_array_capacity(a) < 2*lean_array_size(a) + 1);
        }
        size_t & sz  = lean_to_array(r)->m_size;
        object ** it = lean_array_cptr(r) + sz;
        *it = v;
        sz++;
        return r;
    }

`lean_copy_expand_array_nonlinear` first stops the program on an array that `Array.markLinear`
marked, and then runs `lean_copy_expand_array`, whose memory effect is `ArrayCopies`
(`Contract/ArrayCopy.lean`).

`lean_array_push(a, v)` writes in place only on an exclusive array with a free slot; that branch
is `ArrayPushInPlace` (`arrayPushEntry`). On every other array it makes a copy with a free slot and
then writes in place on the copy. The copy of a full exclusive array has capacity
`(m_capacity + 1) * 2`. The copy of an array that is not exclusive has that capacity only if
`m_capacity < 2 * m_size + 1`, and the capacity of `a` otherwise. A full array is below that bound,
so one formula gives the capacity of every copy (`pushCapacity`).

This module states these branches as a second contract with the same C signature, under its own
entry `arrayPushCopyEntry`, so the meaning of `arrayPushEntry` and of every claim that uses it is
unchanged. The contract leaves out an array shared between threads whose last reference is given up
(`m_rc = -1`): a call on it has no admitted result.

* `pushCapacity`: the capacity of the copy, and `lt_pushCapacity`: it has a free slot.
  `CopyRule.push`: the copies of `lean_array_push`.
* `ArrayPushCopy`: the rule, the copy and the push in place on it (`AfterCopy`).
* `arrayPushCopyEntry`: the entry `lean_object * lean_array_push(lean_object *, lean_object *)`
  with that rule (`Entry.afterCopy`).
* `ArrayPushCopy.result_rep`: **the meaning of the rule**: if the argument represents `xs` by
  `arrayRep E`, the pushed value represents `y` by `E`, every value that `E` relates is a C
  object pointer value and the call keeps `E`, the result represents `xs ++ [y]`, for every
  element representation `E`, every array and every heap image.
* `ArrayPushCopy.exists_beside`: the rule admits a call whenever the changes of the old objects run
  (`TakesElementsBeside`), and it leaves a new array beside them.
* `ArrayPushCopy.exclusive_exists`, `ArrayPushCopy.shared_exists`: **non-vacuity**: the rule
  admits a call on every full exclusive array whose block is freeable, and on every shared array
  (`m_rc > 1`, or a persistent one, `m_rc = 0`) with a writable count word whose elements are
  tagged scalar words or pointers to other valid blocks with readable and writable count words
  (`IncrementReady`, the words `lean_inc` runs on).
* `ArrayPushCopy.result_rep_nat`: the premises of `result_rep` hold for the tagged natural
  numbers (`MemRep.nat`).
* `includesOf_arrayPushCopy`: a runtime extended by the entry includes the contract.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots ArrayWritable arrayRep MemRep
  arrayAllocationMemory arrayAllocationMemory_exists)

/-- The capacity of the copy that `lean_array_push` makes of an array of `size` elements and
`capacity` slots: `(capacity + 1) * 2` when `capacity < 2 * size + 1`, else `capacity`. -/
def pushCapacity (size capacity : Nat) : Nat :=
  if capacity < 2 * size + 1 then (capacity + 1) * 2 else capacity

/-- The copy has a free slot for the pushed value. -/
theorem lt_pushCapacity {size capacity : Nat} (le : size ≤ capacity) :
    size < pushCapacity size capacity := by
  unfold pushCapacity
  split <;> omega

/-- The copies of `lean_array_push`: an array with one reference is copied when it is full, and the
copy has the capacity `pushCapacity`. -/
def CopyRule.push : CopyRule where
  capacity := pushCapacity
  exclusive size old := size = old
  room le := Nat.le_of_lt (lt_pushCapacity le)

/--
The calls of `lean_object * lean_array_push(lean_obj_arg a, lean_obj_arg v)` that copy `a`
(`AfterCopy`): `a` points to offset 0 of an array object in a valid block. It is full if it is
exclusive (`m_rc = 1`). The runtime copies it into an array of capacity `pushCapacity` at
`memory.nextBlock` and pushes `v` in place on the copy (`ArrayPushInPlace`), which is the result.
-/
def ArrayPushCopy : List Value → Memory.State → Value → Memory.State → Prop :=
  AfterCopy .push ArrayPushInPlace

/-- The registry entry of `lean_object * lean_array_push(lean_object *, lean_object *)` with the
rule `ArrayPushCopy` at every ghost: the branches that `arrayPushEntry` leaves out. -/
def arrayPushCopyEntry : Entry :=
  arrayPushEntry.afterCopy .push

namespace ArrayPushCopy

variable {arguments : List Value} {memory later finalMemory : Memory.State} {result : Value}

/-- **A copying push represents the list with the pushed entry last.** If the array argument
represents `xs` by `arrayRep E`, the pushed value represents `y` by `E`, every value that `E`
relates in `memory` is a value of type `lean_object *`, and the call keeps `E` (every entry a
value represents in `memory` it represents in `finalMemory`), the result represents `xs ++ [y]`
by `arrayRep E` in `finalMemory`, for every element representation `E`. -/
theorem result_rep {B : Type} {E : MemRep B} {a x : Value} {xs : List B} {y : B}
    (call : ArrayPushCopy [a, x] memory result finalMemory)
    (array : (arrayRep E).holds memory xs a) (element : E.holds memory y x)
    (words : ∀ {z w}, E.holds memory z w →
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) w)
    (keeps : ∀ {z w}, E.holds memory z w → E.holds finalMemory z w) :
    (arrayRep E).holds finalMemory (xs ++ [y]) result := by
  obtain ⟨block, capacity, elements', rest, copy, same, valid, fields, slots', fits, -, copies,
    push⟩ := call
  obtain ⟨block', capacity', elements, rfl, fields', length, slots, all⟩ := array
  obtain ⟨first, rfl⟩ := List.cons.inj same
  obtain rfl : block = block' := (Value.pointer.inj first).1.symm
  have length' := fields'.size_eq fields
  obtain rfl := slots.unique slots' (by omega)
  have objects : ∀ e ∈ elements,
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) e := by
    intro e mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact words (all i (by omega) hi)
  obtain rfl := push.result_eq
  obtain ⟨finalFields, -, -, after⟩ :=
    push.after (copies.fields valid fits (CopyRule.push.room fields.2.2.2.1))
  refine ⟨memory.nextBlock, _, elements ++ [x], rfl, by simpa [length] using finalFields,
    by simp [length], ArrayPushInPlace.slots after (copies.slots valid objects) rfl, ?_⟩
  intro i hx he
  by_cases old : i < xs.length
  · rw [List.getElem_append_left old, List.getElem_append_left (by omega)]
    exact keeps (all i old (by omega))
  · have at_end : i = xs.length := by simp at hx; omega
    subst at_end
    rw [List.getElem_concat_length rfl, List.getElem_concat_length length.symm]
    exact keeps element

/-- **A copying push runs beside the old objects.** On an array in a valid block that is full if it
is exclusive, whose copy fits in 64 bits, the rule admits a call whenever the changes of the old
objects run (`TakesElementsBeside`, from `memory` to `later`). The result is a new array beside them
(`NewArray`), whose slots hold the elements and the pushed value when the elements are values of type
`lean_object *`. -/
theorem exists_beside {block : Block} {capacity : Nat} {elements : List Value} {x : Value}
    (valid : memory.validBlock block)
    (fields : ArrayFields memory block elements.length capacity)
    (slots : ArraySlots memory block elements)
    (full : DecRef.CountAt memory block Offset.zero 1 → elements.length = capacity)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (fits : arrayDataOffset + 8 * pushCapacity elements.length capacity < UInt64.size)
    (takes : TakesElementsBeside block elements memory later) :
    ∃ finalMemory, ArrayPushCopy [.pointer block Offset.zero, x] memory
        (.pointer memory.nextBlock Offset.zero) finalMemory ∧
      later.nextBlock = memory.nextBlock ∧
      NewArray later finalMemory (pushCapacity elements.length capacity) (elements.length + 1) ∧
      ((∀ element ∈ elements, Scalar.CanonicalFor
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) element) →
        ArraySlots finalMemory memory.nextBlock (elements ++ [x])) := by
  obtain ⟨copy, frontier, array, copied, call⟩ :=
    AfterCopy.exists_beside (rule := .push) (inPlace := ArrayPushInPlace) valid fields slots fits
      full takes
  obtain ⟨finalMemory, push, pushed, contents⟩ :=
    array.push (lt_pushCapacity fields.2.2.2.1) canonical
  rw [frontier] at push contents
  exact ⟨finalMemory, call _ _ _ push, frontier, pushed, fun objects =>
    contents elements rfl (copied objects)⟩

/-- **NON-VACUITY of the exclusive branch.** On every full array (`ArrayFields` of size and
capacity `capacity`) in a valid block whose slots hold its elements, with `m_rc = 1` and a block
that `Memory.State.mallocFree` frees, and every value of type `lean_object *` such that the
object size of the copy fits in 64 bits, the rule admits a call, whose result is the fresh array
at `memory.nextBlock`. -/
theorem exclusive_exists {block : Block} {capacity : Nat} {elements : List Value} {x : Value}
    {freed : Memory.State} (valid : memory.validBlock block)
    (fields : ArrayFields memory block capacity capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = capacity) (exclusive : DecRef.CountAt memory block Offset.zero 1)
    (freeable : memory.mallocFree block = some freed)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (fits : arrayDataOffset + 8 * pushCapacity capacity capacity < UInt64.size) :
    ∃ finalMemory, ArrayPushCopy [.pointer block Offset.zero, x] memory
      (.pointer memory.nextBlock Offset.zero) finalMemory := by
  subst length
  obtain ⟨finalMemory, call, -⟩ := exists_beside valid fields slots (fun _ => rfl) canonical fits
    (.inl ⟨exclusive, .mallocFree valid freeable⟩)
  exact ⟨finalMemory, call⟩

end ArrayPushCopy

/-- A word that `lean_inc` can run on in `memory`: a tagged scalar word, or a pointer to offset 0
of a block other than `block` whose count word is readable and writable. -/
def IncrementReady (memory : Memory.State) (block : Block) (word : Value) : Prop :=
  (∃ w : UInt64, word = .long w ∧ w % 2 = 1) ∨
    ∃ element rc, word = .pointer element Offset.zero ∧ element ≠ block ∧
      DecRef.CountAt memory element Offset.zero rc ∧
      memory.validAccess .int32 element 0 .writable = true

/-- **The increments of a list of words run** when `lean_inc` can run on each of them
(`IncrementReady`) and their blocks are valid. They keep the block `block`, to which no word
points. -/
theorem IncrementsBeside.of_ready {block : Block} (words : List Value) {memory : Memory.State}
    (ready : ∀ word ∈ words, IncrementReady memory block word)
    (valid : ∀ element, .pointer element Offset.zero ∈ words → memory.validBlock element) :
    ∃ counted, IncrementsBeside true words memory counted ∧ memory.AgreesAt counted block := by
  induction words generalizing memory with
  | nil => exact ⟨memory, .nil memory, Memory.State.AgreesAt.refl _ _⟩
  | cons word words ih =>
    rcases ready word List.mem_cons_self with
      ⟨w, same, odd⟩ | ⟨element, rc, rfl, different, count, writable⟩
    · obtain ⟨counted, steps, kept⟩ := ih (fun other member =>
        ready other (List.mem_cons_of_mem _ member)) fun element member =>
          valid element (List.mem_cons_of_mem _ member)
      exact ⟨counted, .cons (.refl fun _ _ => .inl ⟨w, same, odd, rfl⟩) steps, kept⟩
    · obtain ⟨middle, store⟩ := Memory.State.store_exists_of_validAccess memory .int32 element 0
        (.int (CertiLean.Runtime.RcModel.incRefN rc 1).toUInt32) writable
      obtain ⟨counted, steps, kept⟩ := ih (memory := middle) (fun other member => by
          rcases ready other (List.mem_cons_of_mem _ member) with
            scalar | ⟨child, rc', rfl, apart, count', writable'⟩
          · exact .inl scalar
          · have access : middle.validAccess .int32 child 0 .writable = true := by
              rw [Memory.State.validAccess_store store]
              exact writable'
            by_cases same : child = element
            · subst same
              exact .inr ⟨child, _, rfl, apart, DecRef.CountAt.of_store store, access⟩
            · exact .inr ⟨child, rc', rfl, apart, count'.of_store_ne same store, access⟩)
        fun child member => by
          unfold Memory.State.validBlock
          rw [Memory.State.nextBlock_store store]
          exact valid child (List.mem_cons_of_mem _ member)
      exact ⟨counted, .cons ((RunsBeside.increment (valid element List.mem_cons_self)
          ⟨rc, count, .inl store⟩).mono fun _ ran => .inr ⟨element, rfl, ran⟩) steps,
        (Memory.State.store_agreesAt_of_ne different.symm store).trans kept⟩

namespace ArrayPushCopy

variable {memory : Memory.State}

/-- **NON-VACUITY of the shared branch.** On every array (`ArrayFields`) in a valid block whose
slots hold its elements, each a tagged scalar word or a pointer to a valid block other than the
array's own with a readable and writable count word (`IncrementReady`), with a count `rc > 1` or a
persistent count `0` in a writable count word, and every value of type `lean_object *` such that
the object size of the copy fits in 64 bits, the rule admits a call, whose result is the fresh
array at `memory.nextBlock`. -/
theorem shared_exists {block : Block} {size capacity : Nat} {elements : List Value} {x : Value}
    {rc : Int32} (valid : memory.validBlock block)
    (fields : ArrayFields memory block size capacity) (slots : ArraySlots memory block elements)
    (length : elements.length = size)
    (ready : ∀ e ∈ elements, IncrementReady memory block e)
    (validElements : ∀ element, .pointer element Offset.zero ∈ elements →
      memory.validBlock element)
    (count : DecRef.CountAt memory block Offset.zero rc) (shared : 1 < rc ∨ rc = 0)
    (countWritable : memory.validAccess .int32 block 0 .writable = true)
    (canonical :
      Scalar.CanonicalFor (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) x)
    (fits : arrayDataOffset + 8 * pushCapacity size capacity < UInt64.size) :
    ∃ finalMemory, ArrayPushCopy [.pointer block Offset.zero, x] memory
      (.pointer memory.nextBlock Offset.zero) finalMemory := by
  subst length
  have notOne : ¬ DecRef.CountAt memory block Offset.zero 1 := by
    intro one
    obtain rfl := count.unique one
    rcases shared with above | zero
    · exact absurd above (by decide)
    · exact absurd zero (by decide)
  obtain ⟨counted, steps, kept⟩ := IncrementsBeside.of_ready elements ready validElements
  have countedAt : DecRef.CountAt counted block Offset.zero rc := by
    unfold DecRef.CountAt at count ⊢
    rw [← kept.load]
    exact count
  obtain ⟨later, drop⟩ : ∃ later, KeptDrop counted block later := by
    rcases shared with above | rfl
    · obtain ⟨later, store⟩ := Memory.State.store_exists_of_validAccess counted .int32 block 0
        (.int (rc - 1).toUInt32) (by rw [← kept.validAccess]; exact countWritable)
      refine ⟨later, rc, rc - 1, countedAt, CertiLean.Runtime.RcModel.decRef_of_one_lt above,
        .inr ⟨fun same => ?_, store⟩⟩
      have values := congrArg Int32.toInt same
      rw [CertiLean.Runtime.RcModel.toInt_sub_one above] at values
      omega
    · exact ⟨counted, 0, 0, countedAt, CertiLean.Runtime.RcModel.decRef_zero, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨finalMemory, call, -⟩ := exists_beside valid fields slots (fun one => absurd one notOne)
    canonical fits
    (.inr ⟨notOne, counted, steps, .keptDrop (steps.validBlock_iff.mpr valid) drop⟩)
  exact ⟨finalMemory, call⟩

/-- **NON-VACUITY of `result_rep`.** Its premises hold for the tagged natural numbers
(`MemRep.nat`), whose values are tagged words in every memory: every value that `MemRep.nat`
relates is a value of type `lean_object *`, and every call keeps `MemRep.nat`. -/
theorem result_rep_nat {result : Value} {finalMemory : Memory.State}
    {a x : Value} {ns : List Nat} {n : Nat}
    (call : ArrayPushCopy [a, x] memory result finalMemory)
    (array : (arrayRep Source.Claim.MemRep.nat).holds memory ns a)
    (element : Source.Claim.MemRep.nat.holds memory n x) :
    (arrayRep Source.Claim.MemRep.nat).holds finalMemory (ns ++ [n]) result :=
  call.result_rep array element (fun holds => by obtain ⟨-, rfl⟩ := holds; trivial) fun holds =>
    holds

end ArrayPushCopy

/-- **The extended runtime includes the copying contract.** The runtime that extends `base` by
the calls of `arrayPushCopyEntry` at `ghost` (`ContractLayer.Call`) includes that contract at
`ghost` (`ContractLayer.IncludesOf`), for every base runtime and every ghost. -/
theorem includesOf_arrayPushCopy (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf [arrayPushCopyEntry]
      (externalUnion base (ContractLayer.Call [arrayPushCopyEntry] ghost base)) ghost := by
  constructor
  intro external arguments memory trace result finalMemory call
  cases call with
  | entry member external_eq trace_eq rule =>
      exact Or.inr (.entry member external_eq trace_eq rule)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
