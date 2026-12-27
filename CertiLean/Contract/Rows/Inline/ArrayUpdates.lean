/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.ObjectBodies
public meta import CertiLean.Contract.Rows.Inline.Objects
public meta import CertiLean.Contract.Rows.Inline.UpdateBodies

public import CertiLean.Contract.Rows.Inline.ObjectUpdates
public import CertiLean.Contract.Rows.Inline.Objects

/-!
# The claims of the functions that write into arrays

`Array.set`, `Array.uset`, `Array.set!`, `Array.pop`, `Array.swap` and `Array.swapIfInBounds` write
in place when the array has one owner. For each one, the body of the C function does what a contract
says (`refines_array_of`), so the contract is a theorem of the body here and not an assumption.

The domain is the one of the source steps (`Source.Model.ArrayOp.Step`): an array with one owner,
an index in bounds and, for the functions that release an element, an element that is a scalar
object. `Array.swapIfInBounds` also covers an index out of bounds, at every array. The claims say
nothing of an array with more than one owner, which the C function copies first, and the claim of
`Array.set!` says nothing of an index out of bounds, where the C function prints a message.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Array

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify
open ObjectBody (Shape defined object OwnedArray)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The functions that the writes into arrays call. -/
def writing : List (Clight.Ident × Clight.GlobDef) :=
  [defined Shape.array.exclusiveName Shape.array.ensureExclusive, cast,
    defined "lean_array_cptr" ObjectBody.arrayData, Inline.dec, Inline.isScalar] ++
      Inline.isExclusive

/-- The fields that they read. -/
def writingFields : List Field := [countField, sizeField, dataField]

/-- An array with one owner, in a program with the functions and the fields of the writes. -/
theorem owned {code : Code} {program : CheckedProgram} (within : code.In program)
    (callees : writing ⊆ code.callees) (fields : code.fields = writingFields)
    {runtime : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    (data : DataRuntimeIncludes runtime program ids) {memory : Memory.State} {block : Block}
    (live : Live memory block) (one : memory.load .int32 block 0 = some (.int Word32.one)) :
    OwnedArray program runtime memory block where
  nodup := within.nodup
  exclusive _ member := within.callee (callees (List.mem_append_right _ member))
  ensures := within.callee (callees (.head _))
  offset := within.offsets _ (by rw [fields]; exact .head _)
  valid := live.1
  one := one
  casts := within.callee (callees (.tail _ (.head _)))
  datas := within.callee (callees (.tail _ (.tail _ (.head _))))
  drops := within.callee (callees (.tail _ (.tail _ (.tail _ (.head _)))))
  scalars := within.callee (callees (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  layer := data.isScalar
  sizeOffset := within.offsets sizeField (by rw [fields]; exact .tail _ (.head _))
  dataOffset := within.offsets dataField (by rw [fields]; exact .tail _ (.tail _ (.head _)))

/-- The word of an index below the size of an array is the index, and its slot is in the block. -/
theorem index_word {memory : Memory.State} {block : Block} {size capacity i : Nat}
    (fields : Source.Claim.ArrayFields memory block size capacity) (below : i < size) :
    (UInt64.ofNat i).toNat = i ∧ 24 + 8 * i < 2 ^ 64 ∧ i < Source.Model.bound := by
  obtain ⟨-, -, -, le, fits⟩ := fields
  unfold Source.Claim.arrayDataOffset at fits
  have words : UInt64.size = 2 ^ 64 := rfl
  have half : Source.Model.bound = 2 ^ 63 := rfl
  exact ⟨UInt64.toNat_ofNat_of_lt' (by omega), by omega, by omega⟩

/-- The body of `lean_array_uset` does what the contract of an in-place store says. -/
theorem uset_updates {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory after : Memory.State} {block : Block} (owned : OwnedArray program runtime memory block)
    {size capacity index old : Nat} {x : Value}
    (fields : Source.Claim.ArrayFields memory block size capacity) (below : index < size)
    (load : memory.load .int64 block ((Source.Claim.arrayDataOffset + 8 * index : Nat) : Int) =
      some (.long (taggedWord old))) (canonical : Scalar.CanonicalFor object x)
    (writes : memory.store .int64 block ((Source.Claim.arrayDataOffset + 8 * index : Nat) : Int) x =
      some after) :
    Updates program runtime memory ObjectBody.arrayUset
      [.pointer block Offset.zero, .long (UInt64.ofNat index), x] after
      (.pointer block Offset.zero) := by
  obtain ⟨word, fits, -⟩ := index_word fields below
  exact ObjectBody.arrayUset_updates owned (by rw [word]; exact fits) (by rw [word]; exact load)
    (IsScalarRuntimeLayer.taggedWord_odd old) canonical (by rw [word]; exact writes)

/-- `lean_array_uset`. -/
def uset : Code where
  symbol := "lean_array_uset"
  function := ObjectBody.arrayUset
  callees := writing
  fields := writingFields
  dropped := ArrayOp.uset.dropped

/-- `lean_array_fset`. -/
def set : Code where
  symbol := "lean_array_fset"
  function := ObjectBody.fset "lean_array_uset" "v" object ObjectBody.arrayUset
  callees := defined "lean_array_uset" ObjectBody.arrayUset :: unbox :: writing
  fields := writingFields
  dropped := ArrayOp.set.dropped

/-- `lean_array_pop`. -/
def pop : Code where
  symbol := "lean_array_pop"
  function := ObjectBody.arrayPop
  callees := writing
  fields := writingFields
  dropped := ArrayOp.pop.dropped

/-- `lean_array_fswap`. -/
def swap : Code where
  symbol := "lean_array_fswap"
  function := ObjectBody.arrayFswap
  callees := defined "lean_array_uswap" ObjectBody.arrayUswap :: unbox :: writing
  fields := writingFields
  dropped := ArrayOp.swap.dropped

/-- `lean_array_swap`. -/
def swapIfInBounds : Code where
  symbol := "lean_array_swap"
  function := ObjectBody.arraySwap
  callees := defined "lean_array_uswap" ObjectBody.arrayUswap :: unbox :: writing
  fields := writingFields
  dropped := ArrayOp.swapIfInBounds.dropped

/-- `lean_array_set`. -/
def setBang : Code where
  symbol := "lean_array_set"
  function := ObjectBody.arraySetBang
  callees := defined "lean_array_uset" ObjectBody.arrayUset :: unbox :: sizeWord :: writing
  fields := writingFields
  dropped := [true, false, false, false]

/-- **`Array.set!` at an index in bounds**, of an array with one owner, in the place of a scalar
object. -/
def SetBang : Step := fun arguments state finalState result =>
  ∃ t a o i v n c elements k, arguments = [t, .heap a, .tagged i, v] ∧ state.heap a = some o ∧
    o.header.references = .singleThreaded 1 ∧ o.payload = .array n c elements ∧ i < n ∧
    elements[i]? = some (.tagged k) ∧ v.IsObject ∧
    finalState = state.replaceObject a { o with payload := .array n c (elements.set i v) } ∧
    result = .heap a

/-- These calls are calls of `Array.set!`. -/
theorem SetBang.within : SetBang.Within (.calls @_root_.Array.set!.{0}) := by
  rintro _ state _ _ wellFormed ⟨t, a, o, i, v, n, c, elements, k, rfl, found, -, payload, below, -,
    -, rfl, rfl⟩
  obtain ⟨length, array⟩ := exists_array wellFormed found payload
  refine ⟨t, _, rfl, elements.toArray, _, _, rfl, array, i, _, _, rfl, .inl rfl, v, _, _, rfl, rfl,
    rfl, .of_replace ⟨c, ?_⟩⟩
  simp [_root_.Array.set!, length]

/-- **`lean_array_uset` implements `Array.uset`.** -/
@[inline_row _root_.Array.uset]
theorem uset_refines : Refines (ArrayOp.table.Step .uset) Objects uset :=
  refines_array .uset (entry := Contract.arrayUsetEntry) (by simp [ArrayCall.arrayEntries]) rfl rfl
    rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory after _ live - - ⟨block, size,
        capacity, index, old, x, rfl, fields, below, one, load, canonical, writes, rfl⟩
      exact (uset_updates (owned within (fun _ => id) rfl data (live 0 (.head _) block _ rfl) one)
        fields below load canonical writes).meets)
    (by simp [uset])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .scalar (.usize 0), .tagged 0, .tagged 0], _, _,
        ⟨_, 0, _, 0, _, _, _, _, _, 0, rfl, rfl, rfl, rfl, by decide, rfl, trivial, rfl, rfl⟩,
        by passes⟩)

/-- **`lean_array_fset` implements `Array.set`.** -/
@[inline_row _root_.Array.set]
theorem set_refines : Refines (ArrayOp.table.Step .set) Objects set :=
  refines_array .set (entry := Contract.arraySetEntry) (by simp [ArrayCall.arrayEntries]) rfl rfl
    rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory after _ live - - ⟨block, size,
        capacity, index, old, x, rfl, fields, below, one, load, canonical, writes, rfl⟩
      exact (ObjectBody.fset_updates within.nodup (within.callee (.head _))
        (within.callee (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl rfl ObjectBody.object_same (index_word fields below).2.2
        (ObjectBody.canonical_casts canonical)
        (uset_updates (owned within (fun _ member => .tail _ (.tail _ member)) rfl data
          (live 0 (.head _) block _ rfl) one) fields below load canonical writes)).meets)
    (by simp [set])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .tagged 0, .tagged 0, .tagged 0], _, _,
        ⟨_, 0, _, 0, _, _, _, _, _, 0, rfl, rfl, rfl, rfl, by decide, rfl, trivial, rfl, rfl⟩,
        by passes⟩)

/-- **`lean_array_set` implements `Array.set!`** at an index in bounds. -/
@[inline_row _root_.Array.set!]
theorem setBang_refines : Refines (.of _ SetBang SetBang.within) Objects setBang :=
  refines_array_of .set (entry := Contract.arraySetEntry) (by simp [ArrayCall.arrayEntries]) rfl
    rfl
    (fun ⟨t, a, o, i, v, n, c, elements, k, same, rest⟩ => by
      subst same
      exact ⟨[t, .heap a, .tagged i, v, .tagged 0], rfl, t, a, o, i, v, _, n, c, elements, k, rfl,
        rest⟩) [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory after _ live - - ⟨block, size,
        capacity, index, old, x, rfl, fields, below, one, load, canonical, writes, rfl⟩
      have own := live 0 (.head _) block _ rfl
      exact (ObjectBody.arraySetBang_updates within.nodup
        (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.head _))))))))) data.isScalar (within.callee (.tail _ (.head _)))
        (within.callee (.tail _ (.tail _ (.head _)))) (within.callee (.head _)) canonical
        (index_word fields below).2.2 (size_small fields) below
        (Shape.array.word_reads within.nodup
          (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          (within.offsets sizeField (.tail _ (.head _))) (by decide +kernel) own.1 fields.2.1)
        (uset_updates (owned within (fun _ member => .tail _ (.tail _ (.tail _ member))) rfl data
          own one) fields below load canonical writes)).meets)
    (by simp [setBang])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .tagged 0, .tagged 0], _, _,
        ⟨_, 0, _, 0, _, _, _, _, 0, rfl, rfl, rfl, rfl, by decide, rfl, trivial, rfl, rfl⟩,
        by passes⟩)

/-- **`lean_array_pop` implements `Array.pop`.** -/
@[inline_row _root_.Array.pop]
theorem pop_refines : Refines (ArrayOp.table.Step .pop) Objects pop :=
  refines_array .pop (entry := Contract.arrayPopEntry) (by simp [ArrayCall.arrayEntries]) rfl rfl
    rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory after _ live - - ⟨block, size,
        capacity, rfl, fields, one, branch, rfl⟩
      have own := owned within (fun _ => id) rfl data (live 0 (.head _) block _ rfl) one
      rcases branch with ⟨rfl, rfl⟩ | ⟨old, positive, load, writes⟩
      · exact (ObjectBody.arrayPop_reads own fields.2.1).meets
      · obtain ⟨n, rfl⟩ : ∃ n, size = n + 1 := ⟨size - 1, by omega⟩
        exact (ObjectBody.arrayPop_updates own (index_word fields (Nat.lt_succ_self n)).2.1
          fields.2.1 load (IsScalarRuntimeLayer.taggedWord_odd old) writes).meets)
    (by simp [pop])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0], _, _, ⟨_, 0, _, _, _, _, rfl, rfl, rfl, rfl, .inr ⟨0, rfl⟩, rfl, rfl⟩,
        by passes⟩)

/-- The body of `lean_array_uswap` does what the contract of an in-place swap says. -/
theorem uswap_updates {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory middle after : Memory.State} {block : Block}
    (owned : OwnedArray program runtime memory block) {size capacity i j : Nat} {x y : Value}
    (fields : Source.Claim.ArrayFields memory block size capacity) (belowI : i < size)
    (belowJ : j < size)
    (loadI : memory.load .int64 block ((Source.Claim.arrayDataOffset + 8 * i : Nat) : Int) = some x)
    (loadJ : memory.load .int64 block ((Source.Claim.arrayDataOffset + 8 * j : Nat) : Int) = some y)
    (canonicalX : Scalar.CanonicalFor object x) (canonicalY : Scalar.CanonicalFor object y)
    (writesI : memory.store .int64 block ((Source.Claim.arrayDataOffset + 8 * i : Nat) : Int) y =
      some middle)
    (writesJ : middle.store .int64 block ((Source.Claim.arrayDataOffset + 8 * j : Nat) : Int) x =
      some after) :
    Updates program runtime memory ObjectBody.arrayUswap
      [.pointer block Offset.zero, .long (UInt64.ofNat i), .long (UInt64.ofNat j)] after
      (.pointer block Offset.zero) := by
  obtain ⟨wordI, fitsI, -⟩ := index_word fields belowI
  obtain ⟨wordJ, fitsJ, -⟩ := index_word fields belowJ
  exact ObjectBody.arrayUswap_updates owned (by rw [wordI]; exact fitsI)
    (by rw [wordJ]; exact fitsJ) (by rw [wordI]; exact loadI) (by rw [wordJ]; exact loadJ)
    canonicalX canonicalY (by rw [wordI]; exact writesI) (by rw [wordJ]; exact writesJ)

/-- **`lean_array_fswap` implements `Array.swap`.** -/
@[inline_row _root_.Array.swap]
theorem swap_refines : Refines (ArrayOp.table.Step .swap) Objects swap :=
  refines_array .swap (entry := Contract.arraySwapEntry) (by simp [ArrayCall.arrayEntries]) rfl rfl
    rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory after _ live - - ⟨block, size,
        capacity, i, j, x, y, middle, rfl, fields, belowI, belowJ, one, loadI, loadJ, canonicalX,
        canonicalY, writesI, writesJ, rfl⟩
      exact (ObjectBody.arrayFswap_updates within.nodup (within.callee (.tail _ (.head _)))
        (within.callee (.head _)) (index_word fields belowI).2.2 (index_word fields belowJ).2.2
        (uswap_updates (owned within (fun _ member => .tail _ (.tail _ member)) rfl data
          (live 0 (.head _) block _ rfl) one) fields belowI belowJ loadI loadJ canonicalX canonicalY
          writesI writesJ)).meets)
    (by simp [swap])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .tagged 0, .tagged 0, .tagged 0, .tagged 0], _, _,
        ⟨_, 0, _, 0, 0, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by passes⟩)

/-- **`lean_array_swap` implements `Array.swapIfInBounds`.** -/
@[inline_row _root_.Array.swapIfInBounds]
theorem swapIfInBounds_refines :
    Refines (ArrayOp.table.Step .swapIfInBounds) Objects swapIfInBounds :=
  refines_array .swapIfInBounds (entry := Contract.arraySwapIfInBoundsEntry)
    (by simp [ArrayCall.arrayEntries]) rfl rfl rfl [0]
    (by
      rintro _ _ _ _ ⟨_, a, o, _, _, _, _, _, rfl, lookup, -⟩
      exact found_first lookup)
    (by
      rintro program runtime ids ghost within data - _ memory after _ live - - rule
      have swaps {block : Block} {i j n capacity : Nat} (valid : memory.validBlock block)
          (fields : Source.Claim.ArrayFields memory block n capacity)
          (smallI : i < Source.Model.bound) (smallJ : j < Source.Model.bound) :=
        ObjectBody.arraySwap_updates (runtime := runtime) (final := after) within.nodup
          (within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          data.isScalar (within.callee (.tail _ (.head _)))
          (within.callee (.tail _ (.tail _ (.tail _ (.head _))))) (within.callee (.head _))
          (within.offsets sizeField (.tail _ (.head _))) valid smallI smallJ
          (by
            obtain ⟨-, -, -, le, fits⟩ := fields
            unfold Source.Claim.arrayDataOffset at fits
            have words : UInt64.size = 2 ^ 64 := rfl
            omega) fields.2.1
      rcases rule with ⟨block, size, capacity, i, j, x, y, middle, rfl, fields, belowI, belowJ, one,
        loadI, loadJ, canonicalX, canonicalY, writesI, writesJ, rfl⟩ | ⟨block, size, capacity, i, j,
        rfl, fields, smallI, smallJ, outside, rfl, rfl⟩
      · have own := live 0 (.head _) block _ rfl
        exact (swaps own.1 fields (index_word fields belowI).2.2 (index_word fields belowJ).2.2
          (by omega) fun _ _ => uswap_updates
            (owned within (fun _ member => .tail _ (.tail _ member)) rfl data own one) fields belowI
            belowJ loadI loadJ canonicalX canonicalY writesI writesJ).meets
      · exact (swaps (live 0 (.head _) block _ rfl).1 fields smallI smallJ (fun _ => rfl)
          (by omega)).meets)
    (by simp [swapIfInBounds])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .heap 0, .tagged 0, .tagged 0], _, _,
        ⟨_, 0, _, 0, 0, _, _, _, rfl, rfl, rfl, rfl, .inl ⟨_, _, rfl, rfl, rfl, rfl⟩⟩,
        by passes⟩)

end CertiLean.Tactic.Header.Inline.Array
