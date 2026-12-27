/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.UInt

/-!
# The Clight of `lean_uintN_log2`

The pinned Lean 4.37.0 runtime header defines the `@[extern]` implementations of `UInt8.log2`,
…, `USize.log2` with one loop at each width `uintN_t` (`lean.h`, lines 2268, 2306, 2343, 2404
and 2458); for `uint8_t`:

    static inline uint8_t lean_uint8_log2(uint8_t a) {
        uint8_t res = 0;
        while (a >= 2) {
            res++;
            a /= 2;
        }
        return res;
    }

In Clight1 the parameter `a` and the variable `res` live in memory. `res++` and `a /= 2` are the
assignments `res = res + 1` and `a = a / 2` at the promoted type `width.operationType` (`int`
for `uint8_t` and `uint16_t`), cast to `uintN_t` by the assignment; the constants `0`, `1` and
`2` are `int` and the comparison `a >= 2` has type `int`. CompCert's `while (e) s` is
`loop (sequence (if (e) skip else break) s) skip` (`Clight.Swhile`). `log2` is this body at the
width `width` with the parameter `first` (`a`) and the variable `result` (`res`): SimplLocals
lifts both to temporaries, as CompCert 3.18's `clightgen` prints.
-/

@[expose] public section

namespace CertiLean.EmitC.UIntHeaderClight

open CertiLean.CompCert.V318

/-- `while (a >= 2) { res++; a /= 2; }` at the width `width`, for the parameter `first` (`a`) and
the variable `result` (`res`). -/
def log2Loop (width : Width) (first result : Clight.Ident) : Clight.Statement :=
  .loop
    (.sequence
      (.ifThenElse (.binary .greaterEqual (.variable first width.type) (.constInt 2 intType)
        intType) .skip .break)
      (.sequence
        (.assign (.variable result width.type)
          (.binary .add (.variable result width.type) (.constInt 1 intType)
            width.operationType))
        (.assign (.variable first width.type)
          (.binary .div (.variable first width.type) (.constInt 2 intType)
            width.operationType))))
    .skip

/-- `lean_uintN_log2`: `uintN_t res = 0; while (a >= 2) { res++; a /= 2; } return res;` at the
width `width`, with the parameter `first` (`a`) and the variable `result` (`res`). -/
def log2 (width : Width) (first result : Clight.Ident) : Clight.Function where
  returnType := width.type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, width.type)]
  variables := [(result, width.type)]
  temporaries := []
  body :=
    .sequence (.assign (.variable result width.type) (.constInt 0 intType))
      (.sequence (log2Loop width first result) (.return (some (.variable result width.type))))

end CertiLean.EmitC.UIntHeaderClight
