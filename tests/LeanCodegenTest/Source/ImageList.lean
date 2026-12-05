/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim.ImageCount
import LeanCodegen.Tactic.Axioms

/-!
# NON-VACUITY of the list layout (`Encoding.list`, `HeapImage.ofList`)

* the image of `['h', 'i']` by `Encoding.list Encoding.char` is the cons cell of `'h'` (tag `1`,
  `lean_box(104)`) whose tail is the cons cell of `'i'` whose tail is `lean_box(0)`;
* `HeapImage.ofList Char.toNat ['h', 'i']` allocates the cell of `'i'` first and the cell of
  `'h'` second, with the tail field `.ref 0`, and the value of the list is the second cell;
* `stringList_holds`: for every string `text` (the result of `String.toList`, the layout of
  `lean_string_data`), every projection identifiers and every initial memory, the memory of
  `HeapImage.ofList Char.toNat text.toList` holds `text.toList` by `Encoding.list Encoding.char`
  at the value of the list (`Encoding.list_holds_ofList`, every character is below the small-`Nat`
  bound);
* `hi_not_h`: that value does not also hold `['h']` (`Encoding.list`'s `functional`), and the empty
  string's list is `lean_box(0)`;
* `stringList_fresh`: for every nonempty string, that value is a fresh list (`MemRep.Fresh`,
  `Encoding.list_fresh_ofList`);
* `stringList_kept`: for every two strings, the list of the first stays held in the memory after
  the heap image of the second list is built on top of it (`MemRep.image_holds_of_preserves`,
  `HeapImage.preservesExistingBlocks_target`);
* `stringList_count_zero`: for every nonempty string, the store of 0 at the count word of the block
  of its list succeeds, and the memory after it still holds the list
  (`MemRep.image_holds_store_count`, `Encoding.listImage_fieldsFit`);
* `stringList_marked`: for every string, every run of the walk of `lean_mark_persistent`, from
  every worklist, keeps the list held (`MemRep.image_holds_markPersistentMemoryRun`).
-/

namespace LeanCodegenTest.Source.ImageList

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Source.Claim

example : (Encoding.list Encoding.char).image ['h', 'i'] =
    .ctor 1 [.tagged 104, .ctor 1 [.tagged 105, .tagged 0]] := rfl

example : HeapImage.ofList Char.toNat ['h', 'i'] =
    [⟨1, [.tagged 105, .tagged 0]⟩, ⟨1, [.tagged 104, .ref 0]⟩] := rfl

example : HeapImage.listTail ['h', 'i'].length = .ref 1 := rfl

/-- Every character is below the small-`Nat` bound (`2 ^ 63`). -/
theorem char_lt_bound (c : Char) :
    c.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 := by
  rw [LeanCodegen.Runtime.smallNatBound_lean64]
  exact Nat.lt_trans (UInt32.toNat_lt c.val) (by decide)

/-- **Every string's list in memory.** For every string `text`, from every initial memory, the
memory of `HeapImage.ofList Char.toNat text.toList` holds `text.toList` by `Encoding.list
Encoding.char` at the value of the list. -/
theorem stringList_holds (projectionIds : ProjectionHeaderClight.Identifiers) (text : String)
    (initialMemory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds
      ((HeapImage.ofList Char.toNat text.toList).target initialMemory).1 text.toList
      ((HeapImage.listTail text.toList.length).target
        ((HeapImage.ofList Char.toNat text.toList).target initialMemory).2) :=
  Encoding.list_holds_ofList projectionIds Char.toNat (fun _ _ h => Char.toNat_inj.mp h)
    text.toList (fun c _ => char_lt_bound c) initialMemory

/-- The value of `['h', 'i']` in the memory of its heap image does not hold `['h']`. -/
theorem hi_not_h (projectionIds : ProjectionHeaderClight.Identifiers)
    (initialMemory : Memory.State) :
    ¬ (MemRep.image projectionIds (Encoding.list Encoding.char)).holds
      ((HeapImage.ofList Char.toNat ['h', 'i']).target initialMemory).1 ['h']
      ((HeapImage.listTail 2).target
        ((HeapImage.ofList Char.toNat ['h', 'i']).target initialMemory).2) := fun h =>
  nomatch (MemRep.image projectionIds (Encoding.list Encoding.char)).functional _ _ _ _
    (stringList_holds projectionIds "hi" initialMemory) h

/-- The list of the empty string is `lean_box(0)` in every memory. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (memory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds memory "".toList
      (.long (taggedWord 0)) :=
  ⟨1, by decide, rfl⟩

/-- **Every nonempty string's list is a fresh result.** For every nonempty string `text`, from
every initial memory, the value of `text.toList` in the memory of its heap image is a fresh list
`text.toList` by `Encoding.list Encoding.char`. -/
theorem stringList_fresh (projectionIds : ProjectionHeaderClight.Identifiers) (text : String)
    (nonempty : text ≠ "") (initialMemory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).Fresh initialMemory
      ((HeapImage.ofList Char.toNat text.toList).target initialMemory).1 text.toList
      ((HeapImage.listTail text.toList.length).target
        ((HeapImage.ofList Char.toNat text.toList).target initialMemory).2) :=
  Encoding.list_fresh_ofList projectionIds Char.toNat (fun _ _ h => Char.toNat_inj.mp h)
    text.toList (fun empty => nonempty (String.toList_eq_nil_iff.mp empty))
    (fun c _ => char_lt_bound c) initialMemory

/-- **A list stays held under the next list.** For every two strings `first` and `second`, from
every initial memory, the memory of the heap image of `second.toList` built on the memory of the
heap image of `first.toList` still holds `first.toList` at the value of the first list. -/
theorem stringList_kept (projectionIds : ProjectionHeaderClight.Identifiers)
    (first second : String) (initialMemory : Memory.State) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds
      ((HeapImage.ofList Char.toNat second.toList).target
        ((HeapImage.ofList Char.toNat first.toList).target initialMemory).1).1 first.toList
      ((HeapImage.listTail first.toList.length).target
        ((HeapImage.ofList Char.toNat first.toList).target initialMemory).2) :=
  MemRep.image_holds_of_preserves (stringList_holds projectionIds first initialMemory)
    (HeapImage.preservesExistingBlocks_target _ _)

/-- Every image of a string's list fits at every depth: its cells have two object fields and its
characters are tagged. -/
theorem stringList_fieldsFit (l : List Char) (n : Nat) :
    ((Encoding.list Encoding.char).image l).FieldsFit n :=
  Encoding.listImage_fieldsFit _ (fun _ n => by cases n <;> trivial) n l

/-- **A count store keeps a string's list.** For every nonempty string `text`, from every initial
memory, the store of 0 at the count word of the block of the value of `text.toList` in the memory of
its heap image succeeds, and the memory after it still holds `text.toList` at that value. -/
theorem stringList_count_zero (projectionIds : ProjectionHeaderClight.Identifiers) (text : String)
    (nonempty : text ≠ "") (initialMemory : Memory.State) :
    ∃ block later,
      (HeapImage.listTail text.toList.length).target
          ((HeapImage.ofList Char.toNat text.toList).target initialMemory).2 =
        .pointer block Offset.zero ∧
      ((HeapImage.ofList Char.toNat text.toList).target initialMemory).1.store .int32 block 0
          (.int 0) = some later ∧
      (MemRep.image projectionIds (Encoding.list Encoding.char)).holds later text.toList
        ((HeapImage.listTail text.toList.length).target
          ((HeapImage.ofList Char.toNat text.toList).target initialMemory).2) := by
  obtain ⟨block, pointer, -, writable⟩ := HeapImage.writable_target _ initialMemory _
    (HeapImage.listTail_target_mem Char.toNat text.toList
      (fun empty => nonempty (String.toList_eq_nil_iff.mp empty)) initialMemory)
  obtain ⟨later, stored⟩ :=
    Memory.State.store_exists_of_validAccess _ .int32 block 0 (.int 0) writable
  exact ⟨block, later, pointer, stored, MemRep.image_holds_store_count
    (stringList_fieldsFit text.toList) stored (stringList_holds projectionIds text initialMemory)⟩

/-- **`lean_mark_persistent` keeps a string's list.** For every string `text`, from every initial
memory, every run of the walk of `lean_mark_persistent` from the memory of the heap image of
`text.toList`, from every worklist, ends in a memory that still holds `text.toList` at its
value. -/
theorem stringList_marked (projectionIds : ProjectionHeaderClight.Identifiers) (text : String)
    (initialMemory : Memory.State) (input : Clight.ProgramInput)
    {worklist worklist' : List Value} {later : Memory.State}
    (run : MarkPersistentMemoryRun input worklist
      ((HeapImage.ofList Char.toNat text.toList).target initialMemory).1 worklist' later) :
    (MemRep.image projectionIds (Encoding.list Encoding.char)).holds later text.toList
      ((HeapImage.listTail text.toList.length).target
        ((HeapImage.ofList Char.toNat text.toList).target initialMemory).2) :=
  MemRep.image_holds_markPersistentMemoryRun (stringList_fieldsFit text.toList) run
    (stringList_holds projectionIds text initialMemory)

/-- info: #assert_axioms: checked 18, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms stringList_holds hi_not_h stringList_fresh stringList_kept
  Encoding.list_holds_ofList Encoding.list_fresh_ofList MemRep.image_holds_of_preserves
  Image.read_ofList HeapImage.ofList_wellFormed HeapImage.sourceFrom_heap_add
  HeapImage.fresh_target HeapImage.preservesExistingBlocks_target
  stringList_fieldsFit stringList_count_zero stringList_marked HeapImage.listTail_target_mem
  MemRep.image_holds_store_count MemRep.image_holds_markPersistentMemoryRun

end LeanCodegenTest.Source.ImageList
