/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.NameHash
public import CertiLean.Runtime.Header.Inline.UInt

/-!
# The Clight of `lean_uint64_mix_hash` and `lean_uint32_mix_hash`

The pinned Lean 4.37.0 runtime header defines the `@[extern]` implementations of `mixHash` and
`mixHash32` (`lean.h`, lines 2415 and 2425):

    static inline uint64_t lean_uint64_mix_hash(uint64_t h, uint64_t k) {
        uint64_t m = 0xc6a4a7935bd1e995;
        uint64_t r = 47;
        k *= m;
        k ^= k >> r;
        k ^= m;
        h ^= k;
        h *= m;
        return h;
    }
    static inline uint32_t lean_uint32_mix_hash(uint32_t h, uint32_t k) {
        k *= 0xcc9e2d51;
        k ^= k >> 15;
        k *= 0x1b873593;
        h ^= k;
        h = (h << 13) | (h >> 19);
        return h * 5 + 0xe6546b64;
    }

In Clight1 the parameters and the variables live in memory, and a compound assignment `x op= e` is
the assignment `x = x op e`. A constant has the first C type that holds it: `unsigned long` for
`0xc6a4a7935bd1e995`, `unsigned int` for `0xcc9e2d51` and `0xe6546b64`, and `int` for the others.
`mixHash64` and `mixHash32` are these bodies over the identifiers of their names.
-/

@[expose] public section

namespace CertiLean.EmitC.UIntHeaderClight

open CertiLean.CompCert.V318

/-- `x = x op e` at the type `type`, the Clight1 form of the compound assignment `x op= e`. -/
def update (type : Clight.CType) (x : Clight.Ident) (operation : Clight.BinaryOperation)
    (e : Clight.Expr) : Clight.Statement :=
  .assign (.variable x type) (.binary operation (.variable x type) e type)

/-- `lean_uint64_mix_hash` with the parameters `first` (`h`) and `second` (`k`) and the variables
`multiplier` (`m`) and `shift` (`r`). -/
def mixHash64 (first second multiplier shift : Clight.Ident) : Clight.Function :=
  let type := Width.uint64.type
  { returnType := type
    callingConvention := Clight.defaultCallingConvention
    parameters := [(first, type), (second, type)]
    variables := [(multiplier, type), (shift, type)]
    temporaries := []
    body :=
      .sequence (.assign (.variable multiplier type) (.constLong ToClight.murmurMultiplier type))
      (.sequence (.assign (.variable shift type) (.constInt 47 intType))
      (.sequence (update type second .mul (.variable multiplier type))
      (.sequence (update type second .xor
        (.binary .shiftRight (.variable second type) (.variable shift type) type))
      (.sequence (update type second .xor (.variable multiplier type))
      (.sequence (update type first .xor (.variable second type))
      (.sequence (update type first .mul (.variable multiplier type))
        (.return (some (.variable first type))))))))) }

/-- `lean_uint32_mix_hash` with the parameters `first` (`h`) and `second` (`k`). -/
def mixHash32 (first second : Clight.Ident) : Clight.Function :=
  let type := Width.uint32.type
  { returnType := type
    callingConvention := Clight.defaultCallingConvention
    parameters := [(first, type), (second, type)]
    variables := []
    temporaries := []
    body :=
      .sequence (update type second .mul (.constInt 0xcc9e2d51 type))
      (.sequence (update type second .xor
        (.binary .shiftRight (.variable second type) (.constInt 15 intType) type))
      (.sequence (update type second .mul (.constInt 0x1b873593 intType))
      (.sequence (update type first .xor (.variable second type))
      (.sequence (.assign (.variable first type)
        (.binary .or (.binary .shiftLeft (.variable first type) (.constInt 13 intType) type)
          (.binary .shiftRight (.variable first type) (.constInt 19 intType) type) type))
        (.return (some (.binary .add
          (.binary .mul (.variable first type) (.constInt 5 intType) type)
          (.constInt 0xe6546b64 type) type))))))) }

end CertiLean.EmitC.UIntHeaderClight
