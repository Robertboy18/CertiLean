/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight body of `lean_int_emod`

The CompCert 3.18 Clight of the Lean 4.35.0 runtime-header function `lean_int_emod(a1, a2)`
(lean.h:2045-2075, `static inline`, behind the extern `Int.emod`). When
`lean_is_scalar(a1) && lean_is_scalar(a2)` it computes the Euclidean remainder of the two scalars:
on `sizeof(void *) == 8` it stores `n = lean_scalar_to_int64(a1)` and
`d = lean_scalar_to_int64(a2)` in its `int64_t` locals, returns `a1` when `d == 0`, and otherwise
stores `r = n % d`, then `r = (d > 0) ? r + d : r - d` when `r < 0`, and returns
`lean_int64_to_int(r)`; on other word sizes it does the same at `int` with `lean_scalar_to_int`
and `lean_int_to_int`; otherwise it returns the result of the external `lean_int_big_emod(a1, a2)`
(`emodStatement`).

This module holds definitions only; `Tactic.Header.IntEmod` states the execution of
`clight1IntEmodFunction` on small tagged words. The function is in the form before `SimplLocals`
(Clight1), numbered as CompCert 3.18's `clightgen` numbers it for this C text: the
parameters and the locals `n`, `d` and `r` of its two branches are variables in memory
(`EmodIdentifiers`); `_t'1` and `_t'2` hold the results of `lean_scalar_to_int64(a1)` and
`lean_scalar_to_int64(a2)`, `_t'3` the value of the 64-bit conditional, `_t'4` (`resultTemporary`)
the result of `lean_int64_to_int`, `_t'5` and `_t'6` those of `lean_scalar_to_int`, `_t'7` the value
of the 32-bit conditional, `_t'8` the result of `lean_int_to_int`, `_t'9` (`callTemporary`) that of
`lean_int_big_emod`, and `_t'10`, `_t'11` and `_t'12` those of `lean_is_scalar(a1)`, of the `&&` and
of `lean_is_scalar(a2)` (`scalarsStatement`). The `skip`s of `SimplExpr`'s `makeseq` are kept
(`Clight.Statement.makeSeq`).

The definitions are in the namespace of `IntArithDefinitions`, whose `Identifiers` they extend, but
in a module of their own, so that adding them did not change `IntArithDefinitions`. Two library
modules import this one: `Tactic.Header.IntEmod`, which states the execution of
`clight1IntEmodFunction`, and `IntModDefinitions`, which reuses `scalarsStatement` and
`intToIntType`. The root module `LeanCodegen` imports it through `Tactic.Header.IntEmod` and
`Tactic.Header.IntMod`, which imports `IntModDefinitions`. Neither the lowering nor the dispatcher
uses it: no module of `ToClight` or `Tactic.Codegen` imports it, the lowering defines no body for
`lean_int_emod` (`ToClight.intArithDefinitions` lowers only the kinds of `Kind.all`, which has no
remainder), `Tactic.Codegen.DispatcherNodes` has no node for `lean_int_emod`, and
`lean_int_to_int`, which its 32-bit branch calls, has no Clight body here.
-/

namespace LeanCodegen.EmitC.IntArithClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- `lean_is_scalar(a1) && lean_is_scalar(a2)` into `scalarsTemporary`, over the reads `a1` and
`a2` of the parameters: the `makeseq` of the call of `lean_is_scalar(a1)` into
`firstScalarTemporary` and of the `if` that stores `(_Bool)lean_is_scalar(a2)` (through
`secondScalarTemporary`) or `0`. The first statement of `emodStatement`; it is the same
statement as the first one of `binaryStatement`, which keeps its own text so that this module adds
to the library without changing `IntArithDefinitions`. -/
def scalarsStatement (pointer : Clight.CType) (ids : Identifiers) (a1 a2 : Clight.Expr) :
    Clight.Statement :=
  Clight.Statement.makeSeq [
    NatCompareClight.isScalarCall pointer ids.isScalar ids.firstScalarTemporary a1,
    .ifThenElse (.tempVariable ids.firstScalarTemporary uint8Type)
      (Clight.Statement.makeSeq [
        NatCompareClight.isScalarCall pointer ids.isScalar ids.secondScalarTemporary a2,
        .setTemp ids.scalarsTemporary
          (.cast (.tempVariable ids.secondScalarTemporary uint8Type) boolType)])
      (.setTemp ids.scalarsTemporary ScalarClight.zero)]

/-- `lean_object * (int)`, the type of `lean_int_to_int`. -/
def intToIntType (pointer : Clight.CType) : Clight.CType :=
  .function [signedIntType] pointer Clight.defaultCallingConvention

/-- The identifiers of `lean_int_emod` beyond `Identifiers`, whose `isScalar`, `scalarToInt64`,
`int64ToInt`, `first` (`a1`), `second` (`a2`), `firstLongTemporary` (`_t'1`),
`secondLongTemporary` (`_t'2`), `resultTemporary` (`_t'4`), `callTemporary` (`_t'9`),
`firstScalarTemporary` (`_t'10`), `scalarsTemporary` (`_t'11`) and `secondScalarTemporary`
(`_t'12`) it uses. -/
structure EmodIdentifiers where
  /-- `lean_scalar_to_int`. -/
  scalarToInt : Clight.Ident
  /-- `lean_int_to_int`. -/
  intToInt : Clight.Ident
  /-- `lean_int_big_emod`. -/
  bigEmod : Clight.Ident
  /-- The local `n` (`int64_t`) of the 64-bit branch. -/
  longN : Clight.Ident
  /-- The local `d` (`int64_t`) of the 64-bit branch. -/
  longD : Clight.Ident
  /-- The local `r` (`int64_t`) of the 64-bit branch. -/
  longR : Clight.Ident
  /-- The local `n` (`int`, `n__1`) of the 32-bit branch. -/
  intN : Clight.Ident
  /-- The local `d` (`int`, `d__1`) of the 32-bit branch. -/
  intD : Clight.Ident
  /-- The local `r` (`int`, `r__1`) of the 32-bit branch. -/
  intR : Clight.Ident
  /-- `_t'3`: the value of `(d > 0) ? r + d : r - d` at `int64_t`. -/
  longCorrection : Clight.Ident
  /-- `_t'5`: the result of `lean_scalar_to_int(a1)`. -/
  firstInt : Clight.Ident
  /-- `_t'6`: the result of `lean_scalar_to_int(a2)`. -/
  secondInt : Clight.Ident
  /-- `_t'7`: the value of `(d > 0) ? r + d : r - d` at `int`. -/
  intCorrection : Clight.Ident
  /-- `_t'8`: the result of `lean_int_to_int(r)`. -/
  intResult : Clight.Ident

/-- One branch of `lean_int_emod` at the integer type `type` (lean.h:2050-2058 at `int64_t`,
lean.h:2062-2070 at `int`),

```c
type n = toInteger(a1); type d = toInteger(a2);
if (d == 0) { return a1; } else { type r = n % d; if (r < 0) r = (d > 0) ? r + d : r - d;
  return ofInteger(r); }
```

as `SimplExpr` translates it, over the reads `a1` and `a2` of the parameters: the locals `n`, `d`
and `r` live in memory, the temporaries `first` and `second` hold the results of `toInteger(a1)`
and `toInteger(a2)`, `correction` the value of the conditional and `result` that of
`ofInteger(r)`. -/
def emodBranchStatement (pointer type : Clight.CType) (toInteger ofInteger : Clight.Expr)
    (n d r first second correction result : Clight.Ident) (a1 a2 : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [.call (some first) toInteger [a1],
      .assign (.variable n type) (.tempVariable first type)])
    (.sequence
      (Clight.Statement.makeSeq [.call (some second) toInteger [a2],
        .assign (.variable d type) (.tempVariable second type)])
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse (.binary .equal (.variable d type) ScalarClight.zero signedIntType)
          (.sequence (Clight.Statement.makeSeq []) (.return (some a1)))
          (.sequence
            (Clight.Statement.makeSeq [.assign (.variable r type)
              (.binary .mod (.variable n type) (.variable d type) type)])
            (.sequence
              (.sequence (Clight.Statement.makeSeq [])
                (.ifThenElse (.binary .less (.variable r type) ScalarClight.zero signedIntType)
                  (Clight.Statement.makeSeq [
                    .ifThenElse
                      (.binary .greater (.variable d type) ScalarClight.zero signedIntType)
                      (Clight.Statement.makeSeq [.setTemp correction
                        (.cast (.binary .add (.variable r type) (.variable d type) type) type)])
                      (Clight.Statement.makeSeq [.setTemp correction
                        (.cast (.binary .sub (.variable r type) (.variable d type) type) type)]),
                    .assign (.variable r type) (.tempVariable correction type)])
                  .skip))
              (returnCall pointer result ofInteger [.variable r type]))))))

/-- The body of `lean_int_emod` over the reads `a1` and `a2` of its parameters: the scalar tests
(`scalarsStatement`), then on two scalars the branch of `sizeof(void *) == 8`
(`NatCompareClight.wordSizeTest`) at `int64_t` (`lean_scalar_to_int64`, `lean_int64_to_int`) or
the other at `int` (`lean_scalar_to_int`, `lean_int_to_int`), otherwise the external
`lean_int_big_emod(a1, a2)`. -/
def emodStatement (pointer : Clight.CType) (ids : Identifiers) (e : EmodIdentifiers)
    (a1 a2 : Clight.Expr) : Clight.Statement :=
  .sequence (scalarsStatement pointer ids a1 a2)
    (.ifThenElse (.tempVariable ids.scalarsTemporary signedIntType)
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse NatCompareClight.wordSizeTest
          (emodBranchStatement pointer signedLongType
            (.variable ids.scalarToInt64 (scalarToInt64Type pointer))
            (.variable ids.int64ToInt (int64ToIntType pointer)) e.longN e.longD e.longR
            ids.firstLongTemporary ids.secondLongTemporary e.longCorrection ids.resultTemporary
            a1 a2)
          (emodBranchStatement pointer signedIntType
            (.variable e.scalarToInt (NatCompareClight.scalarToIntType pointer))
            (.variable e.intToInt (intToIntType pointer)) e.intN e.intD e.intR e.firstInt
            e.secondInt e.intCorrection e.intResult a1 a2)))
      (returnCall pointer ids.callTemporary
        (.variable e.bigEmod (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- `lean_obj_res lean_int_emod(b_lean_obj_arg a1, b_lean_obj_arg a2)` before `SimplLocals`: the
locals `n`, `d` and `r` of both branches live in memory (`SimplLocals` keeps the order of
`fn_vars`), and the temporaries are listed newest first (`_t'12` to `_t'1`). -/
def clight1IntEmodFunction (pointer : Clight.CType) (ids : Identifiers) (e : EmodIdentifiers) :
    Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := [(e.longN, signedLongType), (e.longD, signedLongType), (e.longR, signedLongType),
    (e.intN, signedIntType), (e.intD, signedIntType), (e.intR, signedIntType)]
  temporaries := [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (e.intResult, pointer), (e.intCorrection, signedIntType), (e.secondInt, signedIntType),
    (e.firstInt, signedIntType), (ids.resultTemporary, pointer),
    (e.longCorrection, signedLongType), (ids.secondLongTemporary, signedLongType),
    (ids.firstLongTemporary, signedLongType)]
  body := emodStatement pointer ids e (.variable ids.first pointer) (.variable ids.second pointer)

end LeanCodegen.EmitC.IntArithClight
