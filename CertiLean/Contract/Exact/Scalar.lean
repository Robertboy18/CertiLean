/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Big.Word
public import CertiLean.Contract.Byte.Array
public import CertiLean.Contract.Byte.Slice
public import CertiLean.Contract.ColdTests
public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.MixHash
public import CertiLean.Contract.Number
public import CertiLean.Contract.Platform
public import CertiLean.Contract.Scalar.Array
public import CertiLean.Contract.Scalar.Empty
public import CertiLean.Contract.Scalar.Export
public import CertiLean.Contract.Scalar.Reads
public import CertiLean.Contract.Scalar.Unbox

/-!
# The contracts on scalars, numbers and scalar arrays have one outcome

The words of the arguments tell the source values (`scalarValue_injective`, `rowValues_injective`), and a
representation of a byte array holds of one array in a memory (`MemRep.functional`). None of these calls changes the
memory but the allocation of an empty double array, whose stores leave one memory (`ScalarReserve.Stores.functional`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (byteArrayRep taggedWord_injective)
open CertiLean.CompCert.V318.Concrete.Runtime.Header (scalarValue rowValue rowValues)

variable {args : List Value} {m out out' : Memory.State} {v v' : Value} {block : Block}

/-! ## Words -/

theorem scalarValue_injective {kind : Source.ScalarKind} {w w' : kind.Word}
    (same : scalarValue kind w = scalarValue kind w') : w = w' := by
  cases kind with
  | uint8 => exact UInt8.toUInt32_inj.mp (Value.int.inj same)
  | uint16 => exact UInt16.toUInt32_inj.mp (Value.int.inj same)
  | uint32 => exact Value.int.inj same
  | uint64 => exact Value.long.inj same
  | usize => exact Value.long.inj same

theorem rowValue_injective {kind : Source.RowKind} {w w' : kind.Word} (same : rowValue kind w = rowValue kind w') :
    w = w' := by
  cases kind with
  | word kind => exact scalarValue_injective same
  | float => exact Value.float.inj same
  | float32 => exact Value.single.inj same

theorem rowValues_injective : ∀ {kinds : List Source.RowKind} {ws ws' : Source.RowKind.Words kinds},
    rowValues kinds ws = rowValues kinds ws' → ws = ws'
  | [], _, _, _ => rfl
  | _ :: _, (_, _), (_, _), same =>
    have parts := List.cons.inj same
    Prod.ext (rowValue_injective parts.1) (rowValues_injective parts.2)

instance ScalarExport.entry_exact {op : Source.Model.ScalarOp} : (ScalarExport.entry op).Exact :=
  .of_one fun first second => by
    obtain ⟨words, word, eval, rfl, rfl, rfl⟩ := first
    obtain ⟨words', word', eval', same, rfl, rfl⟩ := second
    obtain rfl := rowValues_injective same
    obtain rfl := Option.some.inj (eval.symm.trans eval')
    exact ⟨rfl, rfl⟩

instance MixHash.entry_exact {w : Source.Model.HashWord} : (MixHash.entry w).Exact :=
  .of_one fun first second => by
    obtain ⟨a, b, rfl, rfl, rfl⟩ := first
    obtain ⟨a', b', same, rfl, rfl⟩ := second
    have parts := List.cons.inj same
    obtain rfl := scalarValue_injective parts.1
    obtain rfl := scalarValue_injective (List.cons.inj parts.2).1
    exact ⟨rfl, rfl⟩

instance : platformBitsEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨-, value, memory⟩ := first
    obtain ⟨-, value', memory'⟩ := second
    exact ⟨value.trans value'.symm, memory.trans memory'.symm⟩

instance Flag.entry_exact {q : Source.Model.PlatformFlag} : (Flag.entry q).Exact :=
  .of_one fun first second => by
    obtain ⟨-, value, memory⟩ := first
    obtain ⟨-, value', memory'⟩ := second
    exact ⟨value.trans value'.symm, memory.trans memory'.symm⟩

instance BuildNumber.entry_exact {q} : (BuildNumber.entry q).Exact :=
  .of_one fun first second => by
    obtain ⟨-, value, memory⟩ := first
    obtain ⟨-, value', memory'⟩ := second
    exact ⟨value.trans value'.symm, memory.trans memory'.symm⟩

instance {type : Correspondence.ScalarBoxingType} : (objectUnboxEntry type).Exact :=
  .of_one fun first second => ObjectUnbox.result_unique first second

instance {kind : Source.ScalarKind} : (Number.bigNat kind).Exact :=
  .of_one fun first second => by
    obtain ⟨b, n, rfl, read, rfl, rfl⟩ := first
    obtain ⟨b', n', same, read', rfl, rfl⟩ := second
    obtain rfl : b = b' := by simpa using same
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨rfl, rfl⟩

instance {kind : Source.ScalarKind} : (BigWord.bigIntTo kind).Exact :=
  .of_one fun first second => by
    obtain ⟨b, n, rfl, read, rfl, rfl⟩ := first
    obtain ⟨b', n', same, read', rfl, rfl⟩ := second
    obtain rfl : b = b' := by simpa using same
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨rfl, rfl⟩

instance : bigNonnegEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨b, n, rfl, read, rfl, rfl⟩ := first
    obtain ⟨b', n', same, read', rfl, rfl⟩ := second
    obtain rfl : b = b' := by simpa using same
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨rfl, rfl⟩

/-! ## Arrays of bytes and of floats -/

theorem ScalarArray.Read.det {k idx read} : Det (ScalarArray.Read k idx read) := by
  intro args m v v' out out' first second
  obtain ⟨x, xs, is, rfl, held, small, reads, rfl⟩ := first
  obtain ⟨x', xs', is', same, held', small', reads', rfl⟩ := second
  have one := (ScalarArray.read_model held small reads).1
  rw [same] at one
  exact ⟨Option.some.inj (one.symm.trans (ScalarArray.read_model held' small' reads').1), rfl⟩

instance {k idx symbol resultType arity read} :
    (ScalarArray.entry k idx symbol resultType arity read).Exact :=
  .of_one fun first second => ScalarArray.Read.det first second

instance {symbol resultType indexCount read} :
    (byteArrayReadEntry symbol resultType indexCount read).Exact :=
  .of_one fun first second => ScalarArray.Read.det first second

/-- The size of a scalar array is the word at offset 8, whatever the elements are. -/
theorem scalarArraySize_read {k m x xs is v} (held : (Source.Model.ScalarKind.rep k).holds m xs x)
    (reads : ScalarArray.size k .word xs is = some v) :
    ∃ b, x = .pointer b Offset.zero ∧ m.load .int64 b 8 = some v := by
  obtain ⟨b, rfl, size, -⟩ := scalarArraySize_model held
  refine ⟨b, rfl, size.trans ?_⟩
  cases is with
  | nil =>
    have reads : (if xs.length < Source.Model.ScalarIndex.limit .word then
        some (Source.Model.ScalarIndex.encode .word xs.length) else none) = some v := reads
    split at reads
    · exact reads
    · exact nomatch reads
  | cons _ _ => exact nomatch (show (none : Option Value) = some v from reads)

instance : scalarArraySizeEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨k, x, xs, is, rfl, held, -, reads, rfl⟩ := first
    obtain ⟨k', x', xs', is', same, held', -, reads', rfl⟩ := second
    obtain ⟨b, rfl, size⟩ := scalarArraySize_read held reads
    obtain ⟨b', rfl, size'⟩ := scalarArraySize_read held' reads'
    cases (List.cons.inj same).1
    exact ⟨Option.some.inj (size.symm.trans size'), rfl⟩

instance : byteArrayUgetEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : floatArraySizeEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : floatArrayFgetEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : floatArrayUgetEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : byteArrayGetEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : byteArraySizeEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : byteArrayFgetEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : byteArrayValidateEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

instance : byteArrayHashEntry.Exact := .of_one fun first second => ScalarArray.Read.det first second

theorem ByteArrayPairRead.det {read} : Det (ByteArrayPairRead read) := by
  intro args m v v' out out' first second
  obtain ⟨x, y, xs, ys, rfl, held, other, reads, rfl⟩ := first
  obtain ⟨x', y', xs', ys', same, held', other', reads', rfl⟩ := second
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
  obtain rfl := byteArrayRep.functional _ _ _ _ held held'
  obtain rfl := byteArrayRep.functional _ _ _ _ other other'
  exact ⟨Option.some.inj (reads.symm.trans reads'), rfl⟩

instance {symbol resultType read} : (byteArrayPairEntry symbol resultType read).Exact :=
  .of_one fun first second => ByteArrayPairRead.det first second

instance : byteArrayDecEqEntry.Exact := .of_one fun first second => ByteArrayPairRead.det first second

instance : byteArrayDecLtEntry.Exact := .of_one fun first second => ByteArrayPairRead.det first second

theorem Slice.Holds.unique {m : Memory.State} {x : Value} {xs ys : ByteArray} (first : Slice.Holds m x xs)
    (second : Slice.Holds m x ys) : xs = ys := by
  obtain ⟨r, range, -, -, bytes⟩ := first.read_eq
  obtain ⟨r', range', -, -, bytes'⟩ := second.read_eq
  obtain rfl := Option.some.inj (range.symm.trans range')
  exact bytes.symm.trans bytes'

instance Slice.entry_exact : Slice.entry.Exact :=
  .of_one fun first second => by
    obtain ⟨x, y, xs, ys, rfl, held, other, rfl, rfl⟩ := first
    obtain ⟨x', y', xs', ys', same, held', other', rfl, rfl⟩ := second
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
    obtain rfl := held.unique held'
    obtain rfl := other.unique other'
    exact ⟨rfl, rfl⟩

theorem ScalarReserve.Stores.functional {kind n c} (first : ScalarReserve.Stores kind m n c out)
    (second : ScalarReserve.Stores kind m n c out') : out = out' := by
  obtain ⟨a, b, h, s, alloc, count, head, size, last⟩ := first
  obtain ⟨a', b', h', s', alloc', count', head', size', last'⟩ := second
  obtain rfl := Option.some.inj (alloc.symm.trans alloc')
  obtain rfl := Option.some.inj (count.symm.trans count')
  obtain rfl := Option.some.inj (head.symm.trans head')
  obtain rfl := Option.some.inj (size.symm.trans size')
  exact Option.some.inj (last.symm.trans last')

instance : floatArrayEmptyEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨c, small, rfl, rfl, built⟩ := first
    obtain ⟨c', small', same, rfl, built'⟩ := second
    obtain rfl := taggedWord_injective (Source.Model.ScalarKind.capacity_fits small).1
      (Source.Model.ScalarKind.capacity_fits small').1 (Value.long.inj (List.cons.inj same).1)
    exact ⟨rfl, built.functional built'⟩

instance : byteArrayEqColdEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨x, y, xs, ys, rfl, held, other, -, -, rfl, rfl⟩ := first
    obtain ⟨x', y', xs', ys', same, held', other', -, -, rfl, rfl⟩ := second
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using same
    obtain rfl := byteArrayRep.functional _ _ _ _ held held'
    obtain rfl := byteArrayRep.functional _ _ _ _ other other'
    exact ⟨rfl, rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
