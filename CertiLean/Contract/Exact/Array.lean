/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Empty
public import CertiLean.Contract.Array.Replicate
public import CertiLean.Contract.Array.Size
public import CertiLean.Contract.Array.Writes
public import CertiLean.Contract.Exact.Counts

/-!
# The contracts of the array functions have one outcome

The copy of an array for a write (`ArrayCopies.functional`, `AfterCopy.det`), the writes, the reads and the
allocations. The contract of a write that copies a shared array has two kinds of calls, the write in place and the
write on a copy. No call is of both kinds, since the first is for an array with one reference
(`AfterCopy.not_write`, `AfterCopy.not_push`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (arrayDataOffset ArrayFields ArraySlots taggedWord_injective)

variable {args : List Value} {m out out' : Memory.State} {v v' : Value} {block : Block}

/-! ## The copy -/

theorem ArrayCopySlots.functional {inc : Bool} {index : Nat} {xs : List Value}
    (first : ArrayCopySlots block inc index xs m out) (second : ArrayCopySlots block inc index xs m out') :
    out = out' := by
  induction first with
  | nil => cases second; rfl
  | @cons index x xs m stored counted out store count rest ih =>
    cases second with
    | @cons _ _ _ _ stored' counted' _ store' count' rest' =>
      obtain rfl := Option.some.inj (store.symm.trans store')
      have same : counted = counted' := by
        cases inc with
        | false => exact (show counted = stored from count).trans (show counted' = stored from count').symm
        | true =>
          exact IncrementWord.functional (show IncrementWord stored x counted from count)
            (show IncrementWord stored x counted' from count')
      subst same
      exact ih rest'

theorem ArrayCopies.functional {capacity : Nat} {elements : List Value}
    (first : ArrayCopies block capacity elements m out) (second : ArrayCopies block capacity elements m out') :
    out = out' := by
  obtain ⟨empty, allocated, copied, made, sized, ending⟩ := first
  obtain ⟨empty', allocated', copied', made', sized', ending'⟩ := second
  obtain rfl := Option.some.inj (made.symm.trans made')
  obtain rfl := Option.some.inj (sized.symm.trans sized')
  rcases ending with ⟨one, loop, freed⟩ | ⟨many, loop, drop⟩
  · rcases ending' with ⟨-, loop', freed'⟩ | ⟨many', -, -⟩
    · obtain rfl := loop.functional loop'
      exact Option.some.inj (freed.symm.trans freed')
    · exact absurd one many'
  · rcases ending' with ⟨one', -, -⟩ | ⟨-, loop', drop'⟩
    · exact absurd one' many
    · obtain rfl := loop.functional loop'
      exact KeptDrop.functional drop drop'

theorem AfterCopy.det {rule : CopyRule} {inPlace : List Value → Memory.State → Value → Memory.State → Prop}
    (one : Det inPlace) : Det (AfterCopy rule inPlace) := by
  intro args m v v' out out' first second
  obtain ⟨b, old, elements, rest, copy, rfl, -, fields, slots, -, -, copies, write⟩ := first
  obtain ⟨b', old', elements', rest', copy', same, -, fields', slots', -, -, copies', write'⟩ := second
  obtain ⟨rfl, rfl⟩ : b = b' ∧ rest = rest' := by simpa using same
  obtain rfl := slots.unique slots' (fields.size_eq fields')
  obtain rfl := fields.capacity_eq fields'
  obtain rfl := copies.functional copies'
  exact one write write'

/-- No write copies an array with one reference. -/
theorem AfterCopy.not_write {inPlace : List Value → Memory.State → Value → Memory.State → Prop} {rest : List Value}
    (call : AfterCopy .write inPlace (.pointer block Offset.zero :: rest) m v out)
    (one : m.load .int32 block 0 = some (.int Word32.one)) : False := by
  obtain ⟨b, old, elements, rest', copy, same, -, -, -, -, exclusive, -, -⟩ := call
  obtain ⟨rfl, -⟩ : block = b ∧ rest = rest' := by simpa using same
  exact exclusive (countAt_one one)

/-- The contract of a write that copies a shared array has one outcome when the write in place and the write on the
copy have, and no call does both. -/
theorem Entry.counted_exact {entry : Entry} {rule : CopyRule}
    {direct inPlace : List Value → Memory.State → Value → Memory.State → Prop} (oneDirect : Det direct)
    (oneInPlace : Det inPlace)
    (apart : ∀ {args : List Value} {m : Memory.State} {v v' : Value} {out out' : Memory.State},
      direct args m v out → AfterCopy rule inPlace args m v' out' → False) :
    (entry.counted rule direct inPlace).Exact :=
  .of_one fun {_ args m out out' v v'} first second => by
    have first : direct args m v out ∨ AfterCopy rule inPlace args m v out := first
    have second : direct args m v' out' ∨ AfterCopy rule inPlace args m v' out' := second
    rcases first with first | first
    · rcases second with second | second
      · exact oneDirect first second
      · exact (apart first second).elim
    · rcases second with second | second
      · exact (apart second first).elim
      · exact AfterCopy.det oneInPlace first second

/-! ## The writes -/

theorem ArraySetReleases.det {word : Nat → UInt64} (injective : Injective word) :
    Det (ArraySetReleases word) := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, index, old, x, released, rfl, fields, below, -, read, -, drop, stored, rfl⟩ := first
  obtain ⟨b', size', capacity', index', old', x', released', same, fields', below', -, read', -, drop', stored',
    rfl⟩ := second
  obtain ⟨rfl, sameIndex, rfl⟩ : b = b' ∧ word index = word index' ∧ x = x' := by simpa using same
  obtain rfl := injective (index_lt fields below) (index_lt fields' below') sameIndex
  obtain rfl := Option.some.inj (read.symm.trans read')
  obtain rfl := drop.functional drop'
  exact ⟨rfl, Option.some.inj (stored.symm.trans stored')⟩

theorem ArrayPopReleases.det : Det ArrayPopReleases := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, rfl, fields, -, effect, rfl⟩ := first
  obtain ⟨b', size', capacity', same, fields', -, effect', rfl⟩ := second
  obtain rfl : b = b' := by simpa using same
  obtain rfl := fields.size_eq fields'
  refine ⟨rfl, ?_⟩
  rcases effect with ⟨zero, rfl⟩ | ⟨last, stored, positive, read, store, drop⟩
  · rcases effect' with ⟨-, rfl⟩ | ⟨_, _, positive', -⟩
    · rfl
    · omega
  · rcases effect' with ⟨zero', -⟩ | ⟨last', stored', -, read', store', drop'⟩
    · omega
    · obtain rfl := Option.some.inj (read.symm.trans read')
      obtain rfl := Option.some.inj (store.symm.trans store')
      exact drop.functional drop'

theorem ArraySwapInPlace.det : Det ArraySwapInPlace := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, i, j, x, y, middle, rfl, fields, hi, hj, -, readX, readY, -, -, storeY, storeX, rfl⟩ :=
    first
  obtain ⟨b', size', capacity', i', j', x', y', middle', same, fields', hi', hj', -, readX', readY', -, -, storeY',
    storeX', rfl⟩ := second
  obtain ⟨rfl, sameI, sameJ⟩ : b = b' ∧ taggedWord i = taggedWord i' ∧ taggedWord j = taggedWord j' := by
    simpa using same
  obtain rfl := injective_taggedWord (index_lt fields hi) (index_lt fields' hi') sameI
  obtain rfl := injective_taggedWord (index_lt fields hj) (index_lt fields' hj') sameJ
  obtain rfl := Option.some.inj (readX.symm.trans readX')
  obtain rfl := Option.some.inj (readY.symm.trans readY')
  obtain rfl := Option.some.inj (storeY.symm.trans storeY')
  exact ⟨rfl, Option.some.inj (storeX.symm.trans storeX')⟩

/-- The two indices of a swap in place are in bounds. -/
theorem ArraySwapInPlace.inside {i j size capacity : Nat} (call : ArraySwapInPlace args m v out)
    (same : args = [.pointer block Offset.zero, .long (taggedWord i), .long (taggedWord j)])
    (fields : ArrayFields m block size capacity) (hi : i < Source.Model.bound) (hj : j < Source.Model.bound) :
    i < size ∧ j < size := by
  obtain ⟨b, size', capacity', i', j', x, y, middle, rfl, fields', hi', hj', -⟩ := call
  obtain ⟨rfl, sameI, sameJ⟩ : b = block ∧ taggedWord i' = taggedWord i ∧ taggedWord j' = taggedWord j := by
    simpa using same
  obtain rfl := injective_taggedWord (index_lt fields' hi') hi sameI
  obtain rfl := injective_taggedWord (index_lt fields' hj') hj sameJ
  obtain rfl := fields.size_eq fields'
  exact ⟨hi', hj'⟩

theorem ArraySwapIfInBounds.det : Det ArraySwapIfInBounds := by
  intro args m v v' out out' first second
  rcases first with first | ⟨b, size, capacity, i, j, rfl, fields, hi, hj, past, rfl, rfl⟩
  · rcases second with second | ⟨b, size, capacity, i, j, same, fields, hi, hj, past, -, -⟩
    · exact ArraySwapInPlace.det first second
    · have := first.inside same fields hi hj
      omega
  · rcases second with second | ⟨b', size', capacity', i', j', same, -, -, -, -, rfl, rfl⟩
    · have := second.inside rfl fields hi hj
      omega
    · obtain ⟨rfl, -, -⟩ : b = b' ∧ taggedWord i = taggedWord i' ∧ taggedWord j = taggedWord j' := by
        simpa using same
      exact ⟨rfl, rfl⟩

theorem det_arrayPushInPlace : Det ArrayPushInPlace :=
  fun _ _ _ _ _ _ first second => first.det second

/-! ## The entries of the writes -/

instance : arrayPushEntry.Exact := .of_one fun first second => ArrayPushInPlace.det first second

instance : arrayPushCopyEntry.Exact := .of_one fun first second => AfterCopy.det det_arrayPushInPlace first second

instance : arraySetEntry.Exact :=
  .of_one fun first second => ArraySetReleases.det injective_taggedWord (ArraySetInPlace.releases first)
    (ArraySetInPlace.releases second)

instance : arrayUsetEntry.Exact :=
  .of_one fun first second => ArraySetReleases.det injective_ofNat (ArraySetInPlace.releases first)
    (ArraySetInPlace.releases second)

instance : arrayPopEntry.Exact :=
  .of_one fun first second => ArrayPopReleases.det (ArrayPopInPlace.releases first) (ArrayPopInPlace.releases second)

instance : arraySwapEntry.Exact := .of_one fun first second => ArraySwapInPlace.det first second

instance : arraySwapIfInBoundsEntry.Exact := .of_one fun first second => ArraySwapIfInBounds.det first second

/-- A push in place has room, and a copy for a push of an array with one reference has none. -/
theorem AfterCopy.not_push {inPlace : List Value → Memory.State → Value → Memory.State → Prop}
    (direct : ArrayPushInPlace args m v out) (call : AfterCopy .push inPlace args m v' out') : False := by
  obtain ⟨b, size, capacity, x, rfl, fields, room, one, -, -, -⟩ := direct
  obtain ⟨b', old, elements, rest, copy, same, -, fields', -, -, exclusive, -, -⟩ := call
  obtain ⟨rfl, -⟩ : b = b' ∧ [x] = rest := by simpa using same
  have full : elements.length = old := exclusive (countAt_one one)
  have sizes := fields.size_eq fields'
  have capacities := fields.capacity_eq fields'
  omega

instance : arrayPushCountedEntry.Exact :=
  Entry.counted_exact det_arrayPushInPlace det_arrayPushInPlace AfterCopy.not_push

instance : arraySetCountedEntry.Exact :=
  Entry.counted_exact (ArraySetReleases.det injective_taggedWord) (ArraySetReleases.det injective_taggedWord)
    fun direct call => by
      obtain ⟨_, _, _, _, _, _, _, rfl, -, -, one, -⟩ := direct
      exact call.not_write one

instance : arrayUsetCountedEntry.Exact :=
  Entry.counted_exact (ArraySetReleases.det injective_ofNat) (ArraySetReleases.det injective_ofNat)
    fun direct call => by
      obtain ⟨_, _, _, _, _, _, _, rfl, -, -, one, -⟩ := direct
      exact call.not_write one

instance : arrayPopCountedEntry.Exact :=
  Entry.counted_exact ArrayPopReleases.det ArrayPopReleases.det
    fun direct call => by
      obtain ⟨_, _, _, rfl, -, one, -⟩ := direct
      exact call.not_write one

instance : arraySwapCountedEntry.Exact :=
  Entry.counted_exact ArraySwapInPlace.det ArraySwapInPlace.det
    fun direct call => by
      obtain ⟨_, _, _, _, _, _, _, _, rfl, -, -, -, one, -⟩ := direct
      exact call.not_write one

instance : arraySwapIfInBoundsCountedEntry.Exact :=
  Entry.counted_exact ArraySwapIfInBounds.det ArraySwapInPlace.det
    fun direct call => by
      rcases direct with ⟨_, _, _, _, _, _, _, _, rfl, -, -, -, one, -⟩ |
        ⟨b, size, capacity, i, j, rfl, fields, hi, hj, past, -, -⟩
      · exact call.not_write one
      · obtain ⟨b', old, elements, rest, copy, same, valid, fields', -, fits, -, copies, write⟩ := call
        obtain ⟨rfl, rfl⟩ : b = b' ∧
            ([.long (taggedWord i), .long (taggedWord j)] : List Value) = rest := by simpa using same
        have inside := ArraySwapInPlace.inside write rfl (copies.fields valid fits fields'.2.2.2.1) hi hj
        have sizes := fields.size_eq fields'
        omega

/-! ## The reads and the allocations -/

theorem ArrayGetBorrowed.det : Det ArrayGetBorrowed := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, index, rfl, fields, below, rfl, read⟩ := first
  obtain ⟨b', size', capacity', index', same, fields', below', rfl, read'⟩ := second
  obtain ⟨rfl, sameIndex⟩ : b = b' ∧ taggedWord index = taggedWord index' := by simpa using same
  obtain rfl := injective_taggedWord (index_lt fields below) (index_lt fields' below') sameIndex
  exact ⟨Option.some.inj (read.symm.trans read'), rfl⟩

theorem ArrayUgetBorrowed.det : Det ArrayUgetBorrowed := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, index, rfl, -, -, rfl, read⟩ := first
  obtain ⟨b', size', capacity', index', same, -, -, rfl, read'⟩ := second
  obtain ⟨rfl, rfl⟩ : b = b' ∧ index = index' := by simpa using same
  exact ⟨Option.some.inj (read.symm.trans read'), rfl⟩

theorem ArrayGetOwned.det {word : Nat → UInt64} (injective : Injective word) : Det (ArrayGetOwned word) := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, index, rfl, fields, below, read, count⟩ := first
  obtain ⟨b', size', capacity', index', same, fields', below', read', count'⟩ := second
  obtain ⟨rfl, sameIndex⟩ : b = b' ∧ word index = word index' := by simpa using same
  obtain rfl := injective (index_lt fields below) (index_lt fields' below') sameIndex
  obtain rfl := Option.some.inj (read.symm.trans read')
  exact ⟨rfl, count.functional count'⟩

theorem ArrayGetSize.det : Det ArrayGetSize := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, rfl, fields, -, rfl, rfl⟩ := first
  obtain ⟨b', size', capacity', same, fields', -, rfl, rfl⟩ := second
  obtain rfl : b = b' := by simpa using same
  obtain rfl := fields.size_eq fields'
  exact ⟨rfl, rfl⟩

theorem ArrayUsize.det : Det ArrayUsize := by
  intro args m v v' out out' first second
  obtain ⟨b, size, capacity, rfl, fields, rfl, rfl⟩ := first
  obtain ⟨b', size', capacity', same, fields', rfl, rfl⟩ := second
  obtain rfl : b = b' := by simpa using same
  obtain rfl := fields.size_eq fields'
  exact ⟨rfl, rfl⟩

instance : arrayGetBorrowedEntry.Exact := .of_one fun first second => ArrayGetBorrowed.det first second

instance : arrayUgetBorrowedEntry.Exact := .of_one fun first second => ArrayUgetBorrowed.det first second

instance : arrayGetBangBorrowedEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨default, rest, rfl, call⟩ := first
    obtain ⟨default', rest', same, call'⟩ := second
    obtain ⟨-, rfl⟩ : default = default' ∧ rest = rest' := by simpa using same
    exact ArrayGetBorrowed.det call call'

instance : arrayFgetEntry.Exact := .of_one fun first second => ArrayGetOwned.det injective_taggedWord first second

instance : arrayUgetEntry.Exact := .of_one fun first second => ArrayGetOwned.det injective_ofNat first second

instance : arrayGetBangEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨default, rest, rfl, call⟩ := first
    obtain ⟨default', rest', same, call'⟩ := second
    obtain ⟨-, rfl⟩ : default = default' ∧ rest = rest' := by simpa using same
    exact ArrayGetOwned.det injective_taggedWord call call'

instance : arraySizeEntry.Exact := .of_one fun first second => ArrayGetSize.det first second

instance : arrayUsizeEntry.Exact := .of_one fun first second => ArrayUsize.det first second

instance : arrayEmptyEntry.Exact := .of_one fun first second => ArrayEmptyAllocates.det first second

instance : arrayReplicateEntry.Exact := .of_one fun first second => ArrayReplicate.det first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
