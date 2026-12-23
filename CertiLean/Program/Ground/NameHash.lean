/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A model of the hash of a `Name`

The static object of a `Name.str` or `Name.num` literal stores the hash of the name, the computed
field `Name.hash`. Lean computes it with `mixHash` (the extern `lean_uint64_mix_hash`) and
`String.hash` (the extern `lean_string_hash`). Both are opaque, so the kernel cannot evaluate
them. This module gives definitions that the kernel can evaluate:

* `mixHash64`: the body of `lean_uint64_mix_hash` in lean.h, one step of MurmurHash64A.
* `mixHash32`: the body of `lean_uint32_mix_hash` in lean.h, the C function of the extern
  `mixHash32`.
* `stringHashBytes bytes seed`: MurmurHash64A of `bytes` with seed `seed`, read in little-endian
  words of 8 bytes, which is what the runtime computes for `lean_string_hash` over the UTF-8 bytes
  of the string with seed 11 (`stringHash`).
* `numHash`: the hash of a number component.
* `nameHash`: the recursion of `Name.hash` over `mixHash64`, `stringHash` and `numHash`.

The equations `mixHash a b = mixHash64 a b` and `s.hash = stringHash s` are about compiled code,
so no theorem here states them. The test `CertiLeanTest.Program.NameHash` compares the
definitions with the externs in the interpreter, and checks some of their values in the kernel.
-/

namespace CertiLean.EmitC.ToClight

/-- The multiplier of MurmurHash64A, `0xc6a4a7935bd1e995`. -/
def murmurMultiplier : UInt64 := 0xc6a4a7935bd1e995

/-- `mixHash64 h k`: the body of `lean_uint64_mix_hash h k` in lean.h. -/
def mixHash64 (h k : UInt64) : UInt64 :=
  let k := k * murmurMultiplier
  let k := k ^^^ (k >>> 47)
  let k := k ^^^ murmurMultiplier
  (h ^^^ k) * murmurMultiplier

/-- `mixHash32 h k`: the body of `lean_uint32_mix_hash h k` in lean.h. It is the block step of
MurmurHash3 with `k ^= k >> 15` in place of the rotation of `k`. -/
def mixHash32 (h k : UInt32) : UInt32 :=
  let k := k * 0xcc9e2d51
  let k := k ^^^ (k >>> 15)
  let k := k * 0x1b873593
  let h := h ^^^ k
  let h := (h <<< 13) ||| (h >>> 19)
  h * 5 + 0xe6546b64

/-- `murmurWord bytes i`: the little-endian word of the 8 bytes of `bytes` from index `i`. -/
def murmurWord (bytes : ByteArray) (i : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun word j => word ||| ((bytes.get! (i + j)).toUInt64 <<< (8 * j).toUInt64)) 0

/-- `stringHashBytes bytes seed`: MurmurHash64A of `bytes` with seed `seed`. -/
def stringHashBytes (bytes : ByteArray) (seed : UInt64) : UInt64 := Id.run do
  let size := bytes.size
  let mut h : UInt64 := seed ^^^ (size.toUInt64 * murmurMultiplier)
  for w in [0:size / 8] do
    let mut k := murmurWord bytes (8 * w)
    k := k * murmurMultiplier
    k := k ^^^ (k >>> 47)
    k := k * murmurMultiplier
    h := h ^^^ k
    h := h * murmurMultiplier
  let base := 8 * (size / 8)
  if size % 8 > 0 then
    for j in [0:size % 8] do
      h := h ^^^ ((bytes.get! (base + j)).toUInt64 <<< (8 * j).toUInt64)
    h := h * murmurMultiplier
  h := h ^^^ (h >>> 47)
  h := h * murmurMultiplier
  return h ^^^ (h >>> 47)

/-- `stringHash s`: the hash that `lean_string_hash` computes for `s`, MurmurHash64A of the
UTF-8 bytes of `s` with seed 11. -/
def stringHash (s : String) : UInt64 := stringHashBytes s.toUTF8 11

/-- `numHash v`: the hash of the number component `v` of a `Name.num`: `v` below `2 ^ 64`, else
`17`. -/
def numHash (v : Nat) : UInt64 := if v < UInt64.size then v.toUInt64 else 17

/-- `nameHash n`: `Name.hash n` with `mixHash64` and `stringHash` for the two externs. -/
def nameHash : Lean.Name → UInt64
  | .anonymous => 1723
  | .str p s => mixHash64 (nameHash p) (stringHash s)
  | .num p v => mixHash64 (nameHash p) (numHash v)

end CertiLean.EmitC.ToClight
