/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Readback

/-!
# Tests for the extern table

`externTable` groups the modeled externs by the C function of their `@[extern]` attribute and is
pinned here to its generated value. `canonical` maps `Nat.ble` to `Nat.decLe` (both
`lean_nat_dec_le`), `Nat.beq` to `Nat.decEq` (both `lean_nat_dec_eq`) and `UIntN.toBitVec` to
`UIntN.toNat` (both `lean_uintN_to_nat`) and fixes every other name; `UInt8.toNat`, `UInt16.toNat`
and `UInt32.toNat` step by `Prim.uintToNat` on every word, and `UInt64.toNat` by
`Prim.uint64ToNat` on the words below the small-`Nat` bound, a domain that the word `2 ^ 63 - 1`
satisfies. A `Nat.ble` call steps by the `Nat.decLe` primitive (`Prim.cAlias`) for all represented
arguments, the readback `prim?` answers the same call, and a name outside the table and the header
rows (`Nat.pow`) has no primitive step. The `Int` arithmetic steps by `Prim.intArith` at a small
result (`Int.add 2 3`, `Int.neg 3`) and at a big one (`Int.mul 65536 65536`, one fresh MPZ object),
and the readback answers the same calls.
-/

open Lean LeanCodegen LeanCodegen.Source LeanCodegen.Source.Model

namespace LeanCodegenTest.Source.Extern

/-- The generated table: one entry per C function, the extern first, its aliases after it. The
`ofNat` entries have no alias: `UInt8.ofNatLT`, …, `USize.ofNat32` and `Char.ofNatAux`, which
share the unsigned C names, are excluded (`extern_table … except`), and no other constant has the
signed C names `lean_int8_of_nat`, …, `lean_isize_of_nat`. The `ofInt` entries `lean_int8_of_int`,
…, `lean_isize_of_int` and the `ofBitVec` entries `lean_uint8_of_nat_mk`, …, `lean_usize_of_nat_mk`
have no alias either, and neither have the `Int` arithmetic entries `lean_int_neg`, …,
`lean_int_emod` of `IntOp`. -/
example : externTable =
    [("lean_nat_add", [``Nat.add]), ("lean_nat_sub", [``Nat.sub]), ("lean_nat_mul", [``Nat.mul]),
      ("lean_nat_dec_eq", [``Nat.decEq, ``Nat.beq]), ("lean_nat_dec_lt", [``Nat.decLt]),
      ("lean_nat_dec_le", [``Nat.decLe, ``Nat.ble]), ("lean_int_dec_eq", [``Int.decEq]),
      ("lean_int_dec_lt", [``Int.decLt]), ("lean_int_dec_le", [``Int.decLe]),
      ("lean_nat_to_int", [``Int.ofNat]),
      ("lean_usize_to_nat", [``USize.toNat, ``USize.toBitVec]),
      ("lean_uint8_to_nat", [``UInt8.toNat, ``UInt8.toBitVec]),
      ("lean_uint16_to_nat", [``UInt16.toNat, ``UInt16.toBitVec]),
      ("lean_uint32_to_nat", [``UInt32.toNat, ``UInt32.toBitVec]),
      ("lean_uint64_to_nat", [``UInt64.toNat, ``UInt64.toBitVec]),
      ("lean_uint8_of_nat", [``UInt8.ofNat]), ("lean_uint16_of_nat", [``UInt16.ofNat]),
      ("lean_uint32_of_nat", [``UInt32.ofNat]), ("lean_uint64_of_nat", [``UInt64.ofNat]),
      ("lean_usize_of_nat", [``USize.ofNat]), ("lean_int8_of_nat", [``Int8.ofNat]),
      ("lean_int16_of_nat", [``Int16.ofNat]), ("lean_int32_of_nat", [``Int32.ofNat]),
      ("lean_int64_of_nat", [``Int64.ofNat]), ("lean_isize_of_nat", [``ISize.ofNat]),
      ("lean_int8_of_int", [``Int8.ofInt]), ("lean_int16_of_int", [``Int16.ofInt]),
      ("lean_int32_of_int", [``Int32.ofInt]), ("lean_int64_of_int", [``Int64.ofInt]),
      ("lean_isize_of_int", [``ISize.ofInt]), ("lean_uint8_of_nat_mk", [``UInt8.ofBitVec]),
      ("lean_uint16_of_nat_mk", [``UInt16.ofBitVec]),
      ("lean_uint32_of_nat_mk", [``UInt32.ofBitVec]),
      ("lean_uint64_of_nat_mk", [``UInt64.ofBitVec]),
      ("lean_usize_of_nat_mk", [``USize.ofBitVec]), ("lean_int_neg", [``Int.neg]),
      ("lean_int_add", [``Int.add]), ("lean_int_sub", [``Int.sub]), ("lean_int_mul", [``Int.mul]),
      ("lean_int_div", [``Int.tdiv]), ("lean_int_mod", [``Int.tmod]),
      ("lean_int_ediv", [``Int.ediv]), ("lean_int_emod", [``Int.emod])] := rfl

/-- The agreement facts generated for the table: each alias computes its extern (the natural of
the bit vector, for `USize.toBitVec`, `UInt8.toBitVec`, `UInt16.toBitVec`, `UInt32.toBitVec` and
`UInt64.toBitVec`). -/
example : (∀ n m : Nat, n.beq m = decide (n = m)) ∧ (∀ n m : Nat, n.ble m = decide (n ≤ m)) ∧
    (∀ n : USize, n.toBitVec.toNat = n.toNat) ∧ (∀ n : UInt8, n.toBitVec.toNat = n.toNat) ∧
    (∀ n : UInt16, n.toBitVec.toNat = n.toNat) ∧ (∀ n : UInt32, n.toBitVec.toNat = n.toNat) ∧
    ∀ n : UInt64, n.toBitVec.toNat = n.toNat :=
  externTable_agree

example : canonical ``Nat.ble = ``Nat.decLe := by decide
example : canonical ``Nat.beq = ``Nat.decEq := by decide
example : canonical ``Nat.add = ``Nat.add := by decide
example : canonical ``USize.toBitVec = ``USize.toNat := by decide
example : canonical ``UInt8.decEq = ``UInt8.decEq := by decide
example : canonical ``UInt8.toBitVec = ``UInt8.toNat := by decide
example : canonical ``UInt32.toBitVec = ``UInt32.toNat := by decide
example : canonical ``UInt64.toBitVec = ``UInt64.toNat := by decide
example : ``Nat.ble ∈ primNames ∧ ``Nat.beq ∈ primNames := by decide
example : ``Nat.pow ∉ primNames := by decide

/-- `Nat.ble` on represented arguments steps by the `Nat.decLe` primitive, for all arguments. -/
example {s : Runtime.State} {a b : Nat} {va vb : Runtime.Value} (ha : NatRep s a va)
    (hb : NatRep s b vb) :
    Prim ``Nat.ble [va, vb] s s (boolVal (Nat.ble a b)) := by
  rw [externTable_agree.2.1]
  exact .cAlias (by decide) (by decide) (.natDecLe ha hb)

/-- `Nat.beq` on represented arguments steps by the `Nat.decEq` primitive, for all arguments. -/
example {s : Runtime.State} {a b : Nat} {va vb : Runtime.Value} (ha : NatRep s a va)
    (hb : NatRep s b vb) :
    Prim ``Nat.beq [va, vb] s s (boolVal (Nat.beq a b)) := by
  rw [externTable_agree.1]
  exact .cAlias (by decide) (by decide) (.natDecEq ha hb)

/-- The readback answers `Nat.ble 3 5` with `true`, at every state. -/
example (s : rt.State) : prim? ``Nat.ble [.tagged 3, .tagged 5] s = some (s, boolVal true) := rfl

/-- The readback answers `Nat.beq 3 5` with `false`, at every state. -/
example (s : rt.State) : prim? ``Nat.beq [.tagged 3, .tagged 5] s = some (s, boolVal false) := rfl

/-- The readback answers `USize.toBitVec 5` with the tagged `Nat` `5`, at every state. -/
example (s : rt.State) : prim? ``USize.toBitVec [.scalar (.usize 5)] s = some (s, .tagged 5) :=
  rfl

/-- The readback answers `UInt16.toBitVec 7` with the tagged `Nat` `7`, at every state. -/
example (s : rt.State) : prim? ``UInt16.toBitVec [.scalar (.uint16 7)] s = some (s, .tagged 7) :=
  rfl

/-- The readback answers `UInt64.toBitVec 5` with the tagged `Nat` `5`, at every state. -/
example (s : rt.State) : prim? ``UInt64.toBitVec [.scalar (.uint64 5)] s = some (s, .tagged 5) :=
  rfl

/-- The readback answers no `UInt64.toNat` call on the word `2 ^ 63`, which is not below the
small-`Nat` bound. -/
example (s : rt.State) : prim? ``UInt64.toNat [.scalar (.uint64 9223372036854775808)] s = none :=
  rfl

/-- The domain premise of `Prim.uint64ToNat` is satisfiable: the largest word below the
small-`Nat` bound, `2 ^ 63 - 1`, steps to the tagged `Nat` `2 ^ 63 - 1`. -/
example {s : Runtime.State} :
    Prim ``UInt64.toNat [.scalar (.uint64 9223372036854775807)] s s
      (.tagged 9223372036854775807) :=
  .uint64ToNat (by decide)

/-- `UInt64.toBitVec n` steps by the `UInt64.toNat` step (`Prim.cAlias`) for every word `n` below
`2 ^ 63`. -/
example {s : Runtime.State} (n : UInt64) (small : n.toNat < 2 ^ 63) :
    Prim ``UInt64.toBitVec [.scalar (.uint64 n)] s s (.tagged n.toNat) :=
  .cAlias (by decide) (by decide) (.uint64ToNat small)

/-- `UInt8.toNat a` steps by `Prim.uintToNat` for every word `a`, with no additional
small-Nat-bound premise on the word. -/
example {s : Runtime.State} (a : UInt8) :
    Prim ``UInt8.toNat [.scalar (.uint8 a)] s s (.tagged a.toNat) :=
  .uintToNat (kind := .uint8) rfl rfl

/-- `UInt32.toBitVec v` steps by the `UInt32.toNat` step (`Prim.cAlias`) for every word `v`. -/
example {s : Runtime.State} (v : UInt32) :
    Prim ``UInt32.toBitVec [.scalar (.uint32 v)] s s (.tagged v.toNat) :=
  .cAlias (by decide) (by decide) (.uintToNat (kind := .uint32) rfl rfl)

/-- `Int.add 2 3` steps by `Prim.intArith` to the tagged `Int` `5` and keeps the state: the
premises of the step hold at a small result. -/
example (s : Runtime.State) : Prim ``Int.add [.tagged 2, .tagged 3] s s (.tagged 5) :=
  .intArith (op := .add) (is := [2, 3]) (i := 5)
    (.cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil)) rfl
    (.inl ⟨by decide, rfl, rfl⟩)

/-- `Int.neg 3` steps to the tagged payload of `-3`, the word `2 ^ 32 - 3`. -/
example (s : Runtime.State) : Prim ``Int.neg [.tagged 3] s s (.tagged 4294967293) :=
  .intArith (op := .neg) (is := [3]) (i := -3) (.cons (.inl ⟨by decide, rfl⟩) .nil) rfl
    (.inl ⟨by decide, rfl, rfl⟩)

/-- `Int.mul 65536 65536` steps to one fresh MPZ object holding `2 ^ 32`: the premises of the step
hold at a big result. -/
example (s : Runtime.State) :
    Prim ``Int.mul [.tagged 65536, .tagged 65536] s
      (Runtime.State.allocate s (intObject 4294967296)).1
      (Runtime.State.allocate s (intObject 4294967296)).2 :=
  .intArith (op := .mul) (is := [65536, 65536]) (i := 4294967296)
    (.cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil)) rfl
    (.inr ⟨by decide, rfl, rfl⟩)

/-- The readback answers `Int.add 2 3` with the tagged `Int` `5`, at every state. -/
example (s : rt.State) : prim? ``Int.add [.tagged 2, .tagged 3] s = some (s, .tagged 5) := rfl

/-- The readback answers `Int.neg 3` with the tagged payload of `-3`, at every state. -/
example (s : rt.State) : prim? ``Int.neg [.tagged 3] s = some (s, .tagged 4294967293) := rfl

/-- The readback answers `Int.mul 65536 65536` with one fresh MPZ object holding `2 ^ 32`. -/
example (s : rt.State) :
    prim? ``Int.mul [.tagged 65536, .tagged 65536] s =
      some (Runtime.State.allocate s (intObject 4294967296)) := rfl

/-- `Int.pow` is outside the `Int` arithmetic table and the header rows. -/
example : ``Int.pow ∉ primNames := by decide

/-- `Nat.pow` is outside the table and the header rows: it has no primitive step. -/
example {vs : List Runtime.Value} {s s' : Runtime.State} {r : Runtime.Value} :
    ¬Prim ``Nat.pow vs s s' r :=
  fun h => absurd h.mem_primNames (by decide)

end LeanCodegenTest.Source.Extern
