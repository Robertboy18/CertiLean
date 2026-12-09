/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.IntEmodDefinitions

/-!
# The Clight body of `lean_int_mod`

The CompCert 3.18 Clight of the Lean 4.35.0 runtime-header function `lean_int_mod(a1, a2)`
(lean.h:1978-2000, `static inline`, behind the extern `Int.tmod`,
Init/Data/Int/DivMod/Basic.lean:210). When `lean_is_scalar(a1) && lean_is_scalar(a2)` it computes
the truncated remainder of the two scalars: on `sizeof(void *) == 8` it stores
`v1 = lean_scalar_to_int64(a1)` and `v2 = lean_scalar_to_int64(a2)` in its `int64_t` locals,
returns `a1` when `v2 == 0`, and otherwise returns `lean_int64_to_int(v1 % v2)`; on other word
sizes it does the same at `int` with `lean_scalar_to_int` and `lean_int_to_int`; otherwise it
returns the result of the external `lean_int_big_mod(a1, a2)` (`modStatement`).

This module holds definitions only; `Tactic.Header.IntMod` states the execution of
`clight1IntModFunction` on small tagged words. The function is in the form before `SimplLocals`
(Clight1), numbered as CompCert 3.18's `clightgen` numbers it for this C text
(`f_lean_int_mod`): the parameters and the locals `v1` and `v2` of its two branches are variables in
memory (`ModIdentifiers`); `_t'1` and `_t'2` hold the results of `lean_scalar_to_int64(a1)` and
`lean_scalar_to_int64(a2)`, `_t'3` (`resultTemporary`) the result of `lean_int64_to_int`, `_t'4` and
`_t'5` those of `lean_scalar_to_int`, `_t'6` the result of `lean_int_to_int`, `_t'7`
(`callTemporary`) that of `lean_int_big_mod`, and `_t'8`, `_t'9` and `_t'10` those of
`lean_is_scalar(a1)`, of the `&&` and of `lean_is_scalar(a2)` (`scalarsStatement` of
`IntEmodDefinitions`). The `skip`s of `SimplExpr`'s `makeseq` are kept (`Clight.Statement.makeSeq`).

The definitions are in the namespace of `IntArithDefinitions`, whose `Identifiers` they extend, in
a module of their own over `IntEmodDefinitions`, whose `scalarsStatement` and `intToIntType` they
reuse. One library module imports this one, `Tactic.Header.IntMod`, which states the execution of
`clight1IntModFunction`, and through it the root module `LeanCodegen`. Neither the lowering nor
the dispatcher uses it: no module of `ToClight` or `Tactic.Codegen` imports it, the lowering
defines no body for `lean_int_mod` (`ToClight.intArithDefinitions` lowers only the kinds of
`Kind.all`, which has no remainder), `Tactic.Codegen.DispatcherNodes` has no node for
`lean_int_mod`, and `lean_int_to_int`, which its 32-bit branch calls, has no Clight body here.
-/

namespace LeanCodegen.EmitC.IntArithClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The identifiers of `lean_int_mod` beyond `Identifiers`, whose `isScalar`, `scalarToInt64`,
`int64ToInt`, `first` (`a1`), `second` (`a2`), `firstLongTemporary` (`_t'1`),
`secondLongTemporary` (`_t'2`), `resultTemporary` (`_t'3`), `callTemporary` (`_t'7`),
`firstScalarTemporary` (`_t'8`), `scalarsTemporary` (`_t'9`) and `secondScalarTemporary`
(`_t'10`) it uses. -/
structure ModIdentifiers where
  /-- `lean_scalar_to_int`. -/
  scalarToInt : Clight.Ident
  /-- `lean_int_to_int`. -/
  intToInt : Clight.Ident
  /-- `lean_int_big_mod`. -/
  bigMod : Clight.Ident
  /-- The local `v1` (`int64_t`) of the 64-bit branch. -/
  longFirst : Clight.Ident
  /-- The local `v2` (`int64_t`) of the 64-bit branch. -/
  longSecond : Clight.Ident
  /-- The local `v1` (`int`, `v1__1`) of the 32-bit branch. -/
  intFirst : Clight.Ident
  /-- The local `v2` (`int`, `v2__1`) of the 32-bit branch. -/
  intSecond : Clight.Ident
  /-- `_t'4`: the result of `lean_scalar_to_int(a1)`. -/
  firstInt : Clight.Ident
  /-- `_t'5`: the result of `lean_scalar_to_int(a2)`. -/
  secondInt : Clight.Ident
  /-- `_t'6`: the result of `lean_int_to_int(v1 % v2)`. -/
  intResult : Clight.Ident

/-- One branch of `lean_int_mod` at the integer type `type` (lean.h:1982-1987 at `int64_t`,
lean.h:1990-1995 at `int`),

```c
type v1 = toInteger(a1); type v2 = toInteger(a2);
if (v2 == 0) return a1; else return ofInteger(v1 % v2);
```

as `SimplExpr` translates it, over the reads `a1` and `a2` of the parameters: the locals `v1` and
`v2` live in memory, the temporaries `first` and `second` hold the results of `toInteger(a1)` and
`toInteger(a2)`, and `result` that of `ofInteger(v1 % v2)`. -/
def modBranchStatement (pointer type : Clight.CType) (toInteger ofInteger : Clight.Expr)
    (v1 v2 first second result : Clight.Ident) (a1 a2 : Clight.Expr) : Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [.call (some first) toInteger [a1],
      .assign (.variable v1 type) (.tempVariable first type)])
    (.sequence
      (Clight.Statement.makeSeq [.call (some second) toInteger [a2],
        .assign (.variable v2 type) (.tempVariable second type)])
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse (.binary .equal (.variable v2 type) ScalarClight.zero signedIntType)
          (.sequence (Clight.Statement.makeSeq []) (.return (some a1)))
          (returnCall pointer result ofInteger
            [.binary .mod (.variable v1 type) (.variable v2 type) type]))))

/-- The body of `lean_int_mod` over the reads `a1` and `a2` of its parameters: the scalar tests
(`scalarsStatement`), then on two scalars the branch of `sizeof(void *) == 8`
(`NatCompareClight.wordSizeTest`) at `int64_t` (`lean_scalar_to_int64`, `lean_int64_to_int`) or
the other at `int` (`lean_scalar_to_int`, `lean_int_to_int`), otherwise the external
`lean_int_big_mod(a1, a2)`. -/
def modStatement (pointer : Clight.CType) (ids : Identifiers) (m : ModIdentifiers)
    (a1 a2 : Clight.Expr) : Clight.Statement :=
  .sequence (scalarsStatement pointer ids a1 a2)
    (.ifThenElse (.tempVariable ids.scalarsTemporary signedIntType)
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse NatCompareClight.wordSizeTest
          (modBranchStatement pointer signedLongType
            (.variable ids.scalarToInt64 (scalarToInt64Type pointer))
            (.variable ids.int64ToInt (int64ToIntType pointer)) m.longFirst m.longSecond
            ids.firstLongTemporary ids.secondLongTemporary ids.resultTemporary a1 a2)
          (modBranchStatement pointer signedIntType
            (.variable m.scalarToInt (NatCompareClight.scalarToIntType pointer))
            (.variable m.intToInt (intToIntType pointer)) m.intFirst m.intSecond m.firstInt
            m.secondInt m.intResult a1 a2)))
      (returnCall pointer ids.callTemporary
        (.variable m.bigMod (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_int_mod(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`: the
locals `v1` and `v2` of both branches live in memory (`SimplLocals` keeps the order of
`fn_vars`), and the temporaries are listed newest first (`_t'10` to `_t'1`). -/
def clight1IntModFunction (pointer : Clight.CType) (ids : Identifiers) (m : ModIdentifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := [(m.longFirst, signedLongType), (m.longSecond, signedLongType),
    (m.intFirst, signedIntType), (m.intSecond, signedIntType)]
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (m.intResult, pointer), (m.secondInt, signedIntType), (m.firstInt, signedIntType),
    (ids.resultTemporary, pointer), (ids.secondLongTemporary, signedLongType),
    (ids.firstLongTemporary, signedLongType)]
  body := modStatement pointer ids m (.variable ids.first pointer) (.variable ids.second pointer)

end LeanCodegen.EmitC.IntArithClight
