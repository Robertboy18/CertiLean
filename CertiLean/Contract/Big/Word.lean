/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Number
public import CertiLean.Contract.Of.Nat

import all CertiLean.Contract.Number

/-!
# The contracts of the conversions between big numbers and words

The slow paths of the conversions of `lean.h` between words and numbers are functions of the
runtime:

* `bigUInt64`: `lean_big_uint64_to_nat(uint64_t n)` returns the new object of a word from
  `2 ^ 63` on. It has the domain and the outcomes of `lean_big_usize_to_nat`
  (`Contract.NatArith.family` at `usizeToNat`), since `uint64_t` and `size_t` are one type on LP64.
* `Contract.Number.bigNat kind`: `lean_uintN_of_big_nat(b_lean_obj_arg a)` returns the low bits of a
  big natural number. It changes no memory and borrows its argument. This module adds its row at
  `UIntN.ofNat`, which calls it at every kind.
* `bigIntTo kind`: `lean_intN_of_big_int(b_lean_obj_arg a)` returns the low bits of a big integer,
  as a value of the signed type. It changes no memory and borrows its argument.

`entries` has the contracts of `bigIntTo` and `bigUInt64`, which the initializers of constants use.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.BigWord

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.OfNatClight (Kind)

/-- The contract of `lean_big_uint64_to_nat`. -/
def bigUInt64 : Family Unit Nat where
  all := [()]
  mem_all _ := by simp
  spec _ := ⟨"lean_big_uint64_to_nat", [ScalarClight.uint64Type],
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  Domain _ := NatArith.family.Domain .usizeToNat
  effect _ _ := .built
  Returns := NatArith.Returns
  domain_unique := NatArith.family.domain_unique
  result_eq := NatArith.Returns.result_eq
  returns_exists := fun satisfiable _ _ => NatArith.builds_exists satisfiable.allocates _

/-- The word `2 ^ 63` is in the domain. -/
theorem bigUInt64_exists (op : Unit) :
    ∃ m args n, bigUInt64.Domain op MpzGhost.ofExtent m args n :=
  ⟨Memory.empty, _, _, UInt64.ofNat Source.Model.bound, rfl, by decide, rfl⟩

/-- The callers of `lean_big_uint64_to_nat`. -/
def bigUInt64Callers : List Unit := [()]

/-- The extern whose C function calls it. -/
def bigUInt64Name (_ : Unit) : Lean.Name := ``UInt64.toNat

attribute [contract_family_of bigUInt64_exists called_by bigUInt64Callers bigUInt64Name] bigUInt64

/-- The extern whose C function calls `lean_uintN_of_big_nat`. -/
def natName (kind : Source.ScalarKind) : Lean.Name := kind.ofNatName

attribute [contract_family OfNat.kinds Number.bigNat_rule called_by natName] Number.bigNat

/-- The value of type `intN_t` with the low bits of the integer `i`: the conversion of the 64-bit
word of `i` to `intN_t`. -/
def signedValue (kind : Source.ScalarKind) (i : Int) : Value :=
  let word := UInt64.ofNat (i % 2 ^ 64).toNat
  match kind with
  | .uint8 => .int (Word64.toInt .i8 .signed word)
  | .uint16 => .int (Word64.toInt .i16 .signed word)
  | .uint32 => .int (Word64.toInt .i32 .signed word)
  | .uint64 | .usize => .long word

/-- The contract of `lean_intN_of_big_int`. -/
def bigIntTo (kind : Source.ScalarKind) : Entry where
  spec := ⟨(OfNat.clightKind kind).intBigSymbol,
    [RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
    (OfNat.clightKind kind).signedType⟩
  rule ghost args m rv m' :=
    ∃ block i, args = [.pointer block Offset.zero] ∧
      ghost.intOf m (.pointer block Offset.zero) = some i ∧
      rv = signedValue kind i ∧ m' = m

/-- A big integer has a result at every ghost that reads it. -/
theorem bigIntTo_rule {kind : Source.ScalarKind} {ghost : MpzGhost} {m : Memory.State}
    {block : Block} {i : Int} (read : ghost.intOf m (.pointer block Offset.zero) = some i) :
    (bigIntTo kind).rule ghost [.pointer block Offset.zero] m (signedValue kind i) m :=
  ⟨_, i, rfl, read, rfl, rfl⟩

/-- The extern whose C function calls `lean_intN_of_big_int`. -/
def intName (kind : Source.ScalarKind) : Lean.Name := kind.ofIntName

attribute [contract_family OfNat.kinds bigIntTo_rule called_by intName] bigIntTo

/-- The contracts of `lean_intN_of_big_int` at every kind and of `lean_big_uint64_to_nat`. -/
def entries : List Entry :=
  OfNat.kinds.map bigIntTo ++ bigUInt64.entries

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.BigWord
