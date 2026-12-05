/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight body of `lean_int64_to_int_sint`

`lean.h` (Lean 4.35.0, lines 2815-2818) converts an `Int64` to `Int` through `lean_int64_to_int`:

```c
static inline lean_obj_res lean_int64_to_int_sint(uint64_t a) {
    int64_t arg = (int64_t)a;
    return lean_int64_to_int(arg);
}
```

`IntArithClight.clight1Int64ToIntSintFunction` is that function before `SimplLocals`, in the form
of `IntArithClight.clight1IntToIntFunction` (`lean_int8_to_int` to `lean_int32_to_int`): the
parameter `a` (`Identifiers.argument`) and the local `arg` live in memory, and `_t'1`
(`Identifiers.resultTemporary`) holds the result of `lean_int64_to_int`. clightgen 3.18 gives the
same statements after `SimplLocals` (`Sset _arg (Ecast (Etempvar _a tulong) tlong)`, then the call
of `lean_int64_to_int` on `Etempvar _arg tlong` into `_t'1` and its `return`); unlike the three
narrower conversions, the argument of the call has no cast, since `arg` is already `int64_t`.

Unlike `lean_int8_to_int` to `lean_int32_to_int`, the `Int` of an `Int64` need not be small: on a
value outside `LEAN_MIN_SMALL_INT` to `LEAN_MAX_SMALL_INT`, `lean_int64_to_int` calls the runtime's
`lean_big_int64_to_int` (`LEAN_EXPORT`, lean.h:1845). The row of this body
(`Tactic.Header.IntArith.computes_int64ToIntSint_small`) covers the small values only. The lowering
(`ToClight`) does not emit this body yet.
-/

namespace LeanCodegen.EmitC.IntArithClight

open LeanCodegen.CompCert.V318

/-- The Clight1 function `lean_int64_to_int_sint` (lean.h:2815-2818) at the object pointer
`pointer`, `ids` and the local `arg`: the parameter `a` (`ids.argument`) of type `uint64_t`, the
local `arg` of type `int64_t`, which gets `(int64_t)a`, and the result `_t'1`
(`ids.resultTemporary`) of `lean_int64_to_int(arg)`, returned (`returnCall`). -/
def clight1Int64ToIntSintFunction (pointer : Clight.CType) (ids : Identifiers)
    (arg : Clight.Ident) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.argument, uint64Type)]
  variables := [(arg, signedLongType)]
  temporaries := [(ids.resultTemporary, pointer)]
  body := .sequence
    (Clight.Statement.makeSeq [.assign (.variable arg signedLongType)
      (.cast (.variable ids.argument uint64Type) signedLongType)])
    (returnCall pointer ids.resultTemporary (.variable ids.int64ToInt (int64ToIntType pointer))
      [.variable arg signedLongType])

end LeanCodegen.EmitC.IntArithClight
