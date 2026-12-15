/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Readback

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
and the readback answers the same calls. On a big argument by the tagged zero the remainders
`Int.tmod` and `Int.emod` return that argument with its count incremented and allocate nothing, a
fresh copy is no step, and `Int.tdiv` returns the tagged zero and `Int.add` with zero one fresh
object; the readback answers the same calls. `Nat.div` steps by `Prim.natDiv` (`7 / 2 = 3`, and
`7 / 0 = 0`, Lean's quotient by zero), and the readback answers the same calls. `Nat.mod` steps by
`Prim.natMod` (`7 % 2 = 1`, and `7 % 0 = 7`), and on the big `2 ^ 63` by the tagged zero it returns
that argument with its count incremented, as `lean_nat_big_mod` does, and a fresh copy is no step;
the readback answers the same calls. `Nat.modCore`, which shares the C name `lean_nat_mod`, is
outside the table and the header rows. `Int.natAbs` steps by `Prim.intNatAbs` (`Int.natAbs (-3) =
3` and `Int.natAbs 3 = 3`, tagged), and the readback answers the same calls; on the big `2 ^ 63`
the count of the argument goes up and back to one, and at the single-threaded bound `2 ^ 31 - 1`
it stays stuck, as the C word does: every step there leaves it stuck.
-/

open Lean CertiLean CertiLean.Source CertiLean.Source.Model

namespace CertiLeanTest.Source.Extern

/-- The generated table: one entry per C function, the extern first, its aliases after it. The
`ofNat` entries have no alias: `UInt8.ofNatLT`, …, `USize.ofNat32` and `Char.ofNatAux`, which
share the unsigned C names, are excluded (`extern_table … except`), and no other constant has the
signed C names `lean_int8_of_nat`, …, `lean_isize_of_nat`. The `ofInt` entries `lean_int8_of_int`,
…, `lean_isize_of_int` and the `ofBitVec` entries `lean_uint8_of_nat_mk`, …, `lean_usize_of_nat_mk`
have no alias either, and neither have the `Int` arithmetic entries `lean_int_neg`, …,
`lean_int_emod` of `IntOp` and the last entries `lean_nat_div`, `lean_nat_mod` (`Nat.modCore`,
which shares that C name, is excluded), `lean_nat_abs`, `lean_nat_land`, `lean_nat_lor`,
`lean_nat_lxor` and `lean_nat_shiftr`. -/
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
      ("lean_int_ediv", [``Int.ediv]), ("lean_int_emod", [``Int.emod]),
      ("lean_nat_div", [``Nat.div]), ("lean_nat_mod", [``Nat.mod]),
      ("lean_nat_abs", [``Int.natAbs]), ("lean_nat_land", [``Nat.land]),
      ("lean_nat_lor", [``Nat.lor]), ("lean_nat_lxor", [``Nat.xor]),
      ("lean_nat_shiftr", [``Nat.shiftRight])] := rfl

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

/-- The state of the remainder tests: one MPZ object holding the big `2 ^ 31` with one reference at
the address `0`, and the next address `1`. -/
def bigState : Runtime.State :=
  (Runtime.State.allocate Runtime.State.empty (intObject (2 ^ 31))).1

/-- The object of `bigState` with two references. -/
def bigTwice : Runtime.HeapObject :=
  (intObject (2 ^ 31)).withReferences (.singleThreaded 2)

/-- `Int.tmod` of the big `2 ^ 31` by the tagged zero returns its argument, as `lean_int_big_mod`
runs `lean_inc(a1); return a1;`: the same address `0`, its count incremented to two, nothing
allocated. -/
example : Prim ``Int.tmod [.heap 0, .tagged 0] bigState (bigState.replaceObject 0 bigTwice)
    (.heap 0) :=
  .intArith (op := .tmod) (is := [2 ^ 31, 0]) (i := 2 ^ 31)
    (.cons (.inr ⟨by decide, 0, intObject (2 ^ 31), rfl, rfl, rfl⟩)
      (.cons (.inl ⟨by decide, rfl⟩) .nil))
    (by decide) ⟨rfl, .heap (object := intObject (2 ^ 31)) rfl⟩

/-- `Int.emod` of the big `2 ^ 31` by the tagged zero returns its argument, as
`lean_int_big_emod` does. -/
example : Prim ``Int.emod [.heap 0, .tagged 0] bigState (bigState.replaceObject 0 bigTwice)
    (.heap 0) :=
  .intArith (op := .emod) (is := [2 ^ 31, 0]) (i := 2 ^ 31)
    (.cons (.inr ⟨by decide, 0, intObject (2 ^ 31), rfl, rfl, rfl⟩)
      (.cons (.inl ⟨by decide, rfl⟩) .nil))
    (by decide) ⟨rfl, .heap (object := intObject (2 ^ 31)) rfl⟩

/-- The retaining step keeps the next address: the remainder allocates nothing. -/
example : (bigState.replaceObject 0 bigTwice).next = bigState.next := rfl

/-- A fresh copy of `2 ^ 31` at the next address is no step of `Int.tmod` on these arguments
(`Prim.det`): the remainder returns the address `0`, not `1`. -/
example (s' : Runtime.State) : ¬Prim ``Int.tmod [.heap 0, .tagged 0] bigState s' (.heap 1) :=
  fun h => by
    have retained : Prim ``Int.tmod [.heap 0, .tagged 0] bigState
        (bigState.replaceObject 0 bigTwice) (.heap 0) :=
      .intArith (op := .tmod) (is := [2 ^ 31, 0]) (i := 2 ^ 31)
        (.cons (.inr ⟨by decide, 0, intObject (2 ^ 31), rfl, rfl, rfl⟩)
          (.cons (.inl ⟨by decide, rfl⟩) .nil))
        (by decide) ⟨rfl, .heap (object := intObject (2 ^ 31)) rfl⟩
    cases (Prim.det _ _ _ _ _ _ _ h retained).2

/-- `Int.tdiv` of the big `2 ^ 31` by the tagged zero builds its result, which is the tagged
zero, and keeps the state: `lean_int_big_div` returns its scalar argument `a2`. -/
example : Prim ``Int.tdiv [.heap 0, .tagged 0] bigState bigState (.tagged 0) :=
  .intArith (op := .tdiv) (is := [2 ^ 31, 0]) (i := 0)
    (.cons (.inr ⟨by decide, 0, intObject (2 ^ 31), rfl, rfl, rfl⟩)
      (.cons (.inl ⟨by decide, rfl⟩) .nil))
    (by decide) (.inl ⟨by decide, rfl, rfl⟩)

/-- `Int.add` of the big `2 ^ 31` and the tagged zero builds one fresh MPZ object holding `2 ^ 31`
at the next address `1` (`lean_int_big_add` returns `mpz_to_int` of the sum). -/
example : Prim ``Int.add [.heap 0, .tagged 0] bigState
    (Runtime.State.allocate bigState (intObject (2 ^ 31))).1 (.heap 1) :=
  .intArith (op := .add) (is := [2 ^ 31, 0]) (i := 2 ^ 31)
    (.cons (.inr ⟨by decide, 0, intObject (2 ^ 31), rfl, rfl, rfl⟩)
      (.cons (.inl ⟨by decide, rfl⟩) .nil))
    (by decide) (.inr ⟨by decide, rfl, rfl⟩)

/-- The readback answers both remainders of `2 ^ 31` by zero with the retained address. -/
example : prim? ``Int.tmod [.heap 0, .tagged 0] bigState =
    some (bigState.replaceObject 0 bigTwice, .heap 0) := rfl

example : prim? ``Int.emod [.heap 0, .tagged 0] bigState =
    some (bigState.replaceObject 0 bigTwice, .heap 0) := rfl

/-- The readback answers `Int.add` of `2 ^ 31` and zero with the fresh object. -/
example : prim? ``Int.add [.heap 0, .tagged 0] bigState =
    some (Runtime.State.allocate bigState (intObject (2 ^ 31))) := rfl

/-- `Nat.div 7 2` steps by `Prim.natDiv` to the tagged `3`, at every state. -/
example (s : Runtime.State) : Prim ``Nat.div [.tagged 7, .tagged 2] s s (.tagged 3) :=
  .natDiv (a := 7) (b := 2) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- `Nat.div 7 0` steps to the tagged zero (`7 / 0 = 0`). -/
example (s : Runtime.State) : Prim ``Nat.div [.tagged 7, .tagged 0] s s (.tagged 0) :=
  .natDiv (a := 7) (b := 0) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- The readback answers both quotients with the same tagged results. -/
example (s : rt.State) : prim? ``Nat.div [.tagged 7, .tagged 2] s = some (s, .tagged 3) := rfl

example (s : rt.State) : prim? ``Nat.div [.tagged 7, .tagged 0] s = some (s, .tagged 0) := rfl

/-- `Nat.mod 7 2` steps by `Prim.natMod` to the tagged `1`, at every state. -/
example (s : Runtime.State) : Prim ``Nat.mod [.tagged 7, .tagged 2] s s (.tagged 1) :=
  .natMod (a := 7) (b := 2) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- `Nat.mod 7 0` steps to the tagged `7` (`7 % 0 = 7`): a tagged dividend is not retained. -/
example (s : Runtime.State) : Prim ``Nat.mod [.tagged 7, .tagged 0] s s (.tagged 7) :=
  .natMod (a := 7) (b := 0) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- The readback answers both remainders with the same tagged results. -/
example (s : rt.State) : prim? ``Nat.mod [.tagged 7, .tagged 2] s = some (s, .tagged 1) := rfl

example (s : rt.State) : prim? ``Nat.mod [.tagged 7, .tagged 0] s = some (s, .tagged 7) := rfl

/-- `Int.natAbs (-3)` steps by `Prim.intNatAbs` to the tagged `Nat` `3`, at every state: the
tagged payload of `-3` is the word `2 ^ 32 - 3`. -/
example (s : Runtime.State) : Prim ``Int.natAbs [.tagged 4294967293] s s (.tagged 3) :=
  .intNatAbs (i := -3) (.inl ⟨by decide, rfl⟩) rfl (.natImmediate (by decide))

/-- `Int.natAbs 3` steps to the tagged `3`. -/
example (s : Runtime.State) : Prim ``Int.natAbs [.tagged 3] s s (.tagged 3) :=
  .intNatAbs (i := 3) (.inl ⟨by decide, rfl⟩) rfl (.natImmediate (by decide))

/-- The readback answers both absolute values with the same tagged results. -/
example (s : rt.State) : prim? ``Int.natAbs [.tagged 4294967293] s = some (s, .tagged 3) := rfl

example (s : rt.State) : prim? ``Int.natAbs [.tagged 3] s = some (s, .tagged 3) := rfl

/-- The state of the `Nat` remainder tests: one MPZ object holding the big natural `2 ^ 63` with
one reference at the address `0`. -/
def natBigState : Runtime.State :=
  (Runtime.State.allocate Runtime.State.empty (intObject (2 ^ 63))).1

/-- The object of `natBigState` with two references. -/
def natBigTwice : Runtime.HeapObject :=
  (intObject (2 ^ 63)).withReferences (.singleThreaded 2)

/-- `Nat.mod` of the big `2 ^ 63` by the tagged zero returns its argument, as `lean_nat_big_mod`
runs `lean_inc(a1); return a1;`: the same address `0`, its count incremented to two, nothing
allocated. -/
theorem natMod_retained :
    Prim ``Nat.mod [.heap 0, .tagged 0] natBigState (natBigState.replaceObject 0 natBigTwice)
      (.heap 0) :=
  .natMod (a := 2 ^ 63) (b := 0) (.inr ⟨by decide, 0, intObject (2 ^ 63), rfl, rfl, rfl⟩)
    (.inl ⟨by decide, rfl⟩) ⟨rfl, .heap (object := intObject (2 ^ 63)) rfl⟩

/-- The readback answers that remainder with the retained address. -/
example : prim? ``Nat.mod [.heap 0, .tagged 0] natBigState =
    some (natBigState.replaceObject 0 natBigTwice, .heap 0) := rfl

/-- A fresh copy of `2 ^ 63` at the next address is no step of `Nat.mod` on these arguments
(`Prim.det`): the remainder returns the address `0`, not `1`. -/
example (s' : Runtime.State) : ¬Prim ``Nat.mod [.heap 0, .tagged 0] natBigState s' (.heap 1) :=
  fun h => by cases (Prim.det _ _ _ _ _ _ _ h natMod_retained).2

/-- `Int.natAbs` of the big `2 ^ 63` with one reference: the increment of `lean_nat_abs` and the
drop of `lean_big_int_to_nat` give the count one back. -/
example : (prim? ``Int.natAbs [.heap 0] natBigState).map
    (fun p => (p.1.heap 0).map (·.header.references)) = some (some (.singleThreaded 1)) := rfl

/-- The state of `natBigState` with its object at the single-threaded bound `2 ^ 31 - 1`. -/
def natBigBound : Runtime.State :=
  natBigState.replaceObject 0 ((intObject (2 ^ 63)).withReferences (.singleThreaded (2 ^ 31 - 1)))

/-- `Int.natAbs` of the big `2 ^ 63` at the bound: the increment leaves the exact range, so the
count is stuck, and the drop keeps it stuck. -/
example : (prim? ``Int.natAbs [.heap 0] natBigBound).map
    (fun p => (p.1.heap 0).map (·.header.references)) = some (some .stuck) := rfl

/-- Every step of `Int.natAbs` on the big `2 ^ 63` at the bound, not only the computed one, leaves
the count stuck (`prim?_iff`: the readback is the relation): no step gives the count
`2 ^ 31 - 1` back. -/
example {s' : Runtime.State} {r : Runtime.Value}
    (step : Prim ``Int.natAbs [.heap 0] natBigBound s' r) :
    (s'.heap 0).map (·.header.references) = some .stuck := by
  have computed : prim? ``Int.natAbs [.heap 0] natBigBound = some (s', r) := prim?_iff.2 step
  have stuck : (prim? ``Int.natAbs [.heap 0] natBigBound).map
      (fun p => (p.1.heap 0).map (·.header.references)) = some (some .stuck) := rfl
  rw [computed] at stuck
  exact Option.some.inj stuck

/-- `Nat.land 6 3` steps by `Prim.natLand` to the tagged `2`, at every state. -/
example (s : Runtime.State) : Prim ``Nat.land [.tagged 6, .tagged 3] s s (.tagged 2) :=
  .natLand (a := 6) (b := 3) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- `Nat.lor 6 3` steps by `Prim.natLor` to the tagged `7`, at every state. -/
example (s : Runtime.State) : Prim ``Nat.lor [.tagged 6, .tagged 3] s s (.tagged 7) :=
  .natLor (a := 6) (b := 3) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- `Nat.xor 6 3` steps by `Prim.natXor` to the tagged `5`, at every state. -/
example (s : Runtime.State) : Prim ``Nat.xor [.tagged 6, .tagged 3] s s (.tagged 5) :=
  .natXor (a := 6) (b := 3) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (.natImmediate (by decide))

/-- `Nat.shiftRight 6 1` steps by `Prim.natShiftRight` to the tagged `3`, at every state: the
shift is below `2 ^ 32`. The guard holds at every pair of tagged numbers, since a shift of
`2 ^ 32` or more takes every number below `2 ^ 63` to `0`. -/
example (s : Runtime.State) : Prim ``Nat.shiftRight [.tagged 6, .tagged 1] s s (.tagged 3) :=
  .natShiftRight (a := 6) (b := 1) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
    (Or.inl (by decide)) (.natImmediate (by decide))

/-- The readback answers the four with the same tagged results. -/
example (s : rt.State) : prim? ``Nat.land [.tagged 6, .tagged 3] s = some (s, .tagged 2) := rfl

example (s : rt.State) : prim? ``Nat.lor [.tagged 6, .tagged 3] s = some (s, .tagged 7) := rfl

example (s : rt.State) : prim? ``Nat.xor [.tagged 6, .tagged 3] s = some (s, .tagged 5) := rfl

example (s : rt.State) : prim? ``Nat.shiftRight [.tagged 6, .tagged 1] s = some (s, .tagged 3) :=
  rfl

/-- `Nat.modCore`, which shares the C name `lean_nat_mod`, is outside the table and the header
rows: it has no primitive step. -/
example : ``Nat.modCore ∉ primNames := by decide

/-- `Int.pow` is outside the `Int` arithmetic table and the header rows. -/
example : ``Int.pow ∉ primNames := by decide

/-- `Nat.pow` is outside the table and the header rows: it has no primitive step. -/
example {vs : List Runtime.Value} {s s' : Runtime.State} {r : Runtime.Value} :
    ¬Prim ``Nat.pow vs s s' r :=
  fun h => absurd h.mem_primNames (by decide)

end CertiLeanTest.Source.Extern
