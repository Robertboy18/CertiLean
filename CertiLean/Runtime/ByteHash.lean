/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

@[expose] public section

/-!
# The runtime hash of a byte sequence

Lean 4.37.0 uses `hash_str` on byte arrays and on the UTF-8 bytes of strings.
This is the little-endian model shared by the source steps, the runtime
contracts and the static data for name literals.
-/

namespace CertiLean.EmitC.ToClight

/-- The multiplier of MurmurHash64A, `0xc6a4a7935bd1e995`. -/
def murmurMultiplier : UInt64 := 0xc6a4a7935bd1e995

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

end CertiLean.EmitC.ToClight
