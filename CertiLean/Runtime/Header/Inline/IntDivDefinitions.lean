/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight bodies of `lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod`

The CompCert 3.18 Clight of the four Lean 4.37.0 runtime-header functions of `Int` division
(lean.h:2028-2050, 2076-2098, 2109-2141 and 2143-2173, `static inline`), behind the externs
`Int.tdiv`, `Int.tmod`, `Int.ediv` and `Int.emod` (`Division`). Each one, on
`lean_is_scalar(a1) && lean_is_scalar(a2)`, runs on `sizeof(void *) == 8` a branch at `int64_t`
and otherwise one at `int`, and otherwise returns the result of its external slow path
`lean_int_big_div`, `lean_int_big_mod`, `lean_int_big_ediv` or `lean_int_big_emod`
(`Division.statement`). A branch at the integer type `type` (`divisionBranch`) stores the two
scalars in its locals `x` and `y` of `type` and tests `y == 0`:

* `lean_int_div` (`tdiv`): `type v1 = lean_scalar_to_int(a1); type v2 = lean_scalar_to_int(a2);
  if (v2 == 0) return lean_box(0); else return ofInteger(v1 / v2);`
* `lean_int_mod` (`tmod`): the same with `lean_scalar_to_int64` at `int64_t`, `return a1;` on a
  zero divisor and `v1 % v2`;
* `lean_int_ediv` (`ediv`): `type n = lean_scalar_to_int(a1); type d = lean_scalar_to_int(a2);`
  then `return lean_box(0);` when `d == 0`, otherwise `type q = n / d; type r = n % d;
  if (r < 0) q = (d > 0) ? q - 1 : q + 1; return ofInteger(q);`
* `lean_int_emod` (`emod`): `n` and `d` by `lean_scalar_to_int64` at `int64_t`, `return a1;` when
  `d == 0`, otherwise `type r = n % d; if (r < 0) r = (d > 0) ? r + d : r - d;
  return ofInteger(r);`

Here `ofInteger` is `lean_int64_to_int` at `int64_t` and `lean_int_to_int` at `int`. The quotients
read both scalars with `lean_scalar_to_int` (an `int`) also at `int64_t`, which the assignment
converts (lean.h:2032-2033, 2113-2114); the remainders read them with `lean_scalar_to_int64` at
`int64_t`. On LP64 the scalars are the `int` values from `-2 ^ 31` to `2 ^ 31 - 1`, so `v1 / v2`
and `n / d` at `int64_t` are defined on every nonzero divisor: `-2 ^ 31 / -1` is `2 ^ 31`, which
`lean_int64_to_int` passes to `lean_big_int64_to_int`.

This module holds definitions only; `Contract.Rows.Int.Division` states the executions of the four
functions on small tagged words. The functions are in the form before
`SimplLocals` (Clight1), as CompCert 3.18's `clightgen` translates the C text: the parameters and
the locals of both branches are variables in memory (`DivisionIdentifiers`, `Division.variables`),
`SimplExpr` translates the branches of an `if` before its condition, and the temporaries are
listed newest first (`Division.temporaries`). In the 64-bit branch, `firstLongTemporary` and
`secondLongTemporary` (`_t'1`, `_t'2`) hold the two scalars at the result type of the call
(`Division.readType`: `int64_t` for the remainders, `int` for the quotients), `longBox` the result
of `lean_box(0)` (quotients only), `longCorrection` the value of the conditional (Euclidean only)
and `resultTemporary` the result of `lean_int64_to_int`; the 32-bit branch has the same roles in
`firstInt`, `secondInt`, `intBox`, `intCorrection` and `intResult`; `callTemporary` holds the
result of the slow path and `firstScalarTemporary`, `scalarsTemporary` and `secondScalarTemporary`
those of `lean_is_scalar(a1)`, of the `&&` and of `lean_is_scalar(a2)` (`scalarsStatement`). The
`skip`s of `SimplExpr`'s `makeseq` are kept (`Clight.Statement.makeSeq`).

The definitions are in the namespace of `IntArithDefinitions`, whose `Identifiers` they extend.
This module also holds the kinds of the `Int` functions that the lowering defines (`Kind`, with
`Kind.division`), their definitions in a lowering context (`kindDefinitions`, `definitionsIn`,
with the identifiers `divisionIdentifiersOf`) and their C symbols (`symbolsOf`):
`ToClight.intArithDefinitions` lowers the kinds of `Kind.all`, the division functions
`lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod` included, with the Clight1
`lean_scalar_to_int` that they call. `Tactic.Certify.DispatcherNodes` has no node for the
division functions, and `lean_int_to_int`, which their 32-bit branches call, has no Clight body:
on LP64 those branches do not run.
-/

@[expose] public section

namespace CertiLean.EmitC.IntArithClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- `lean_is_scalar(a1) && lean_is_scalar(a2)` into `scalarsTemporary`, over the reads `a1` and
`a2` of the parameters: the `makeseq` of the call of `lean_is_scalar(a1)` into
`firstScalarTemporary` and of the `if` that stores `(_Bool)lean_is_scalar(a2)` (through
`secondScalarTemporary`) or `0`. The first statement of `Division.statement`; it is the same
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

/-- The four division operations on `Int` of `lean.h`: `lean_int_div` (`Int.tdiv`),
`lean_int_mod` (`Int.tmod`), `lean_int_ediv` (`Int.ediv`) and `lean_int_emod` (`Int.emod`). -/
inductive Division
  | tdiv
  | tmod
  | ediv
  | emod
  deriving DecidableEq, Repr

/-- The four operations, `lean_int_div` first. -/
def Division.all : List Division := [.tdiv, .tmod, .ediv, .emod]

/-- The C symbol of an operation. -/
def Division.symbol : Division → String
  | .tdiv => "lean_int_div"
  | .tmod => "lean_int_mod"
  | .ediv => "lean_int_ediv"
  | .emod => "lean_int_emod"

/-- The C symbol of the big slow path of an operation. -/
def Division.bigName : Division → String
  | .tdiv => "lean_int_big_div"
  | .tmod => "lean_int_big_mod"
  | .ediv => "lean_int_big_ediv"
  | .emod => "lean_int_big_emod"

/-- Whether an operation is a quotient (`lean_int_div`, `lean_int_ediv`): it reads the scalars
with `lean_scalar_to_int` and returns `lean_box(0)` on a zero divisor; a remainder reads them
with `lean_scalar_to_int64` at `int64_t` and returns `a1`. -/
def Division.quotient : Division → Bool
  | .tdiv | .ediv => true
  | .tmod | .emod => false

/-- Whether an operation is Euclidean (`lean_int_ediv`, `lean_int_emod`): it corrects the C
result when the C remainder is negative. -/
def Division.euclidean : Division → Bool
  | .ediv | .emod => true
  | .tdiv | .tmod => false

/-- The result type of the call that reads the scalars in the 64-bit branch: `int` for the
quotients (`lean_scalar_to_int`), `int64_t` for the remainders (`lean_scalar_to_int64`). -/
def Division.readType : Division → Clight.CType
  | .tdiv | .ediv => signedIntType
  | .tmod | .emod => signedLongType

/-- The type `int (lean_object *)` of `lean_scalar_to_int` (quotients) or `int64_t (lean_object *)`
of `lean_scalar_to_int64` (remainders): the function that reads the scalars in the 64-bit branch,
at the result type `Division.readType`. -/
def Division.readerType (op : Division) (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] op.readType Clight.defaultCallingConvention

/-- The identifiers of a division function beyond `Identifiers`, whose `isScalar`,
`scalarToInt64`, `int64ToInt`, `box`, `first` (`a1`), `second` (`a2`), `firstLongTemporary`,
`secondLongTemporary`, `resultTemporary`, `callTemporary`, `firstScalarTemporary`,
`scalarsTemporary` and `secondScalarTemporary` it uses. The locals are those of the C text: `v1`
and `v2` of `lean_int_div` and `lean_int_mod`, `n`, `d`, `q` and `r` of `lean_int_ediv`, and `n`,
`d` and `r` of `lean_int_emod`; each operation uses the fields of its locals
(`Division.variables`) and of its temporaries (`Division.temporaries`). -/
structure DivisionIdentifiers where
  /-- `lean_scalar_to_int`. -/
  scalarToInt : Clight.Ident
  /-- `lean_int_to_int`. -/
  intToInt : Clight.Ident
  /-- The local `v1` or `n` (`int64_t`) of the 64-bit branch. -/
  longFirst : Clight.Ident
  /-- The local `v2` or `d` (`int64_t`) of the 64-bit branch. -/
  longSecond : Clight.Ident
  /-- The local `q` (`int64_t`) of the 64-bit branch of `lean_int_ediv`. -/
  longQuotient : Clight.Ident
  /-- The local `r` (`int64_t`) of the 64-bit branch of the Euclidean operations. -/
  longRemainder : Clight.Ident
  /-- The local `v1` or `n` (`int`, `v1__1` or `n__1`) of the 32-bit branch. -/
  intFirst : Clight.Ident
  /-- The local `v2` or `d` (`int`, `v2__1` or `d__1`) of the 32-bit branch. -/
  intSecond : Clight.Ident
  /-- The local `q` (`int`, `q__1`) of the 32-bit branch of `lean_int_ediv`. -/
  intQuotient : Clight.Ident
  /-- The local `r` (`int`, `r__1`) of the 32-bit branch of the Euclidean operations. -/
  intRemainder : Clight.Ident
  /-- The result of `lean_box(0)` in the 64-bit branch of the quotients. -/
  longBox : Clight.Ident
  /-- The value of the conditional of the correction at `int64_t`. -/
  longCorrection : Clight.Ident
  /-- The result of `lean_scalar_to_int(a1)` in the 32-bit branch. -/
  firstInt : Clight.Ident
  /-- The result of `lean_scalar_to_int(a2)` in the 32-bit branch. -/
  secondInt : Clight.Ident
  /-- The result of `lean_box(0)` in the 32-bit branch of the quotients. -/
  intBox : Clight.Ident
  /-- The value of the conditional of the correction at `int`. -/
  intCorrection : Clight.Ident
  /-- The result of `lean_int_to_int` in the 32-bit branch. -/
  intResult : Clight.Ident

/-- The identifier of the function that reads the scalars in the 64-bit branch:
`lean_scalar_to_int` (`scalarToInt`) for the quotients, `lean_scalar_to_int64`
(`Identifiers.scalarToInt64`) for the remainders. -/
def Division.reader (op : Division) (ids : Identifiers) (d : DivisionIdentifiers) : Clight.Ident :=
  if op.quotient then d.scalarToInt else ids.scalarToInt64

/-- One branch of a division function at the integer type `type`, over the reads `a1` and `a2`
of the parameters:

```c
type x = toInteger(a1); type y = toInteger(a2);
if (y == 0) zero else nonzero
```

as `SimplExpr` translates it: the locals `x` and `y` live in memory, and the temporaries `first`
and `second` hold the results of `toInteger(a1)` and `toInteger(a2)` at its result type `read`,
which the assignments convert to `type`. -/
def divisionBranch (type read : Clight.CType) (toInteger : Clight.Expr)
    (x y first second : Clight.Ident) (a1 a2 : Clight.Expr) (zero nonzero : Clight.Statement) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [.call (some first) toInteger [a1],
      .assign (.variable x type) (.tempVariable first read)])
    (.sequence
      (Clight.Statement.makeSeq [.call (some second) toInteger [a2],
        .assign (.variable y type) (.tempVariable second read)])
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse (.binary .equal (.variable y type) ScalarClight.zero signedIntType)
          zero nonzero)))

/-- The statement of a branch on a zero divisor: `return lean_box(0);` (the result in `box`) for
the quotients, `return a1;` for the remainders. -/
def Division.zero (pointer : Clight.CType) (ids : Identifiers) (box : Clight.Ident)
    (a1 : Clight.Expr) : Division → Clight.Statement
  | .tdiv | .ediv =>
    returnCall pointer box (.variable ids.box (NatToIntClight.bigType pointer)) [ScalarClight.zero]
  | .tmod | .emod => .sequence (Clight.Statement.makeSeq []) (.return (some a1))

/-- `if (r < 0) z = (d > 0) ? z positive w : z negative w;` at `type`, as `SimplExpr` translates
it, the value of the conditional in `correction`: the correction of `lean_int_ediv` (`z = q`,
`w = 1`, `q - 1` or `q + 1`) and of `lean_int_emod` (`z = r`, `w = d`, `r + d` or `r - d`). -/
def correctionStatement (type : Clight.CType) (r d z correction : Clight.Ident)
    (positive negative : Clight.BinaryOperation) (w : Clight.Expr) : Clight.Statement :=
  .sequence (Clight.Statement.makeSeq [])
    (.ifThenElse (.binary .less (.variable r type) ScalarClight.zero signedIntType)
      (Clight.Statement.makeSeq [
        .ifThenElse (.binary .greater (.variable d type) ScalarClight.zero signedIntType)
          (Clight.Statement.makeSeq [.setTemp correction
            (.cast (.binary positive (.variable z type) w type) type)])
          (Clight.Statement.makeSeq [.setTemp correction
            (.cast (.binary negative (.variable z type) w type) type)]),
        .assign (.variable z type) (.tempVariable correction type)])
      .skip)

/-- The statement of a branch on a nonzero divisor at `type`, over the locals `x` (`v1`, `n`),
`y` (`v2`, `d`), `q` and `r`, with `ofInteger` into `result` and the correction in `correction`:
`return ofInteger(x / y);` (`tdiv`), `return ofInteger(x % y);` (`tmod`),
`q = n / d; r = n % d; if (r < 0) q = (d > 0) ? q - 1 : q + 1; return ofInteger(q);` (`ediv`)
and `r = n % d; if (r < 0) r = (d > 0) ? r + d : r - d; return ofInteger(r);` (`emod`). -/
def Division.nonzero (pointer type : Clight.CType) (ofInteger : Clight.Expr)
    (x y q r correction result : Clight.Ident) : Division → Clight.Statement
  | .tdiv =>
    returnCall pointer result ofInteger [.binary .div (.variable x type) (.variable y type) type]
  | .tmod =>
    returnCall pointer result ofInteger [.binary .mod (.variable x type) (.variable y type) type]
  | .ediv =>
    .sequence (Clight.Statement.makeSeq [.assign (.variable q type)
        (.binary .div (.variable x type) (.variable y type) type)])
      (.sequence (Clight.Statement.makeSeq [.assign (.variable r type)
          (.binary .mod (.variable x type) (.variable y type) type)])
        (.sequence (correctionStatement type r y q correction .sub .add ScalarClight.one)
          (returnCall pointer result ofInteger [.variable q type])))
  | .emod =>
    .sequence (Clight.Statement.makeSeq [.assign (.variable r type)
        (.binary .mod (.variable x type) (.variable y type) type)])
      (.sequence (correctionStatement type r y r correction .add .sub (.variable y type))
        (returnCall pointer result ofInteger [.variable r type]))

/-- The body of a division function over the reads `a1` and `a2` of its parameters, with the
slow path `big`: the scalar tests (`scalarsStatement`), then on two scalars the branch of
`sizeof(void *) == 8` (`NatCompareClight.wordSizeTest`) at `int64_t` (`Division.reader`,
`lean_int64_to_int`) or the other at `int` (`lean_scalar_to_int`,
`lean_int_to_int`), otherwise the external `big(a1, a2)`. -/
def Division.statement (op : Division) (pointer : Clight.CType) (ids : Identifiers)
    (d : DivisionIdentifiers) (big : Clight.Ident) (a1 a2 : Clight.Expr) : Clight.Statement :=
  .sequence (scalarsStatement pointer ids a1 a2)
    (.ifThenElse (.tempVariable ids.scalarsTemporary signedIntType)
      (.sequence (Clight.Statement.makeSeq [])
        (.ifThenElse NatCompareClight.wordSizeTest
          (divisionBranch signedLongType op.readType
            (.variable (op.reader ids d) (op.readerType pointer))
            d.longFirst d.longSecond ids.firstLongTemporary ids.secondLongTemporary a1 a2
            (op.zero pointer ids d.longBox a1)
            (op.nonzero pointer signedLongType (.variable ids.int64ToInt (int64ToIntType pointer))
              d.longFirst d.longSecond d.longQuotient d.longRemainder d.longCorrection
              ids.resultTemporary))
          (divisionBranch signedIntType signedIntType
            (.variable d.scalarToInt (NatCompareClight.scalarToIntType pointer))
            d.intFirst d.intSecond d.firstInt d.secondInt a1 a2
            (op.zero pointer ids d.intBox a1)
            (op.nonzero pointer signedIntType (.variable d.intToInt (intToIntType pointer))
              d.intFirst d.intSecond d.intQuotient d.intRemainder d.intCorrection d.intResult))))
      (returnCall pointer ids.callTemporary
        (.variable big (NatCompareClight.binaryType pointer pointer)) [a1, a2]))

/-- The locals of a division function, in the order of the C text (`SimplLocals` keeps the order
of `fn_vars`): `v1` and `v2` (`tdiv`, `tmod`), `n`, `d`, `q` and `r` (`ediv`) or `n`, `d` and `r`
(`emod`) at `int64_t`, then the same at `int`. -/
def Division.variables (d : DivisionIdentifiers) : Division → List (Clight.Ident × Clight.CType)
  | .tdiv | .tmod => [(d.longFirst, signedLongType), (d.longSecond, signedLongType),
      (d.intFirst, signedIntType), (d.intSecond, signedIntType)]
  | .ediv => [(d.longFirst, signedLongType), (d.longSecond, signedLongType),
      (d.longQuotient, signedLongType), (d.longRemainder, signedLongType),
      (d.intFirst, signedIntType), (d.intSecond, signedIntType),
      (d.intQuotient, signedIntType), (d.intRemainder, signedIntType)]
  | .emod => [(d.longFirst, signedLongType), (d.longSecond, signedLongType),
      (d.longRemainder, signedLongType), (d.intFirst, signedIntType),
      (d.intSecond, signedIntType), (d.intRemainder, signedIntType)]

/-- The temporaries of a division function, newest first: those of the scalar tests and of the
slow path, then the 32-bit branch's (`intResult`, `intCorrection` when Euclidean, `intBox` for the
quotients, `secondInt`, `firstInt`), then the 64-bit branch's (`resultTemporary`,
`longCorrection` when Euclidean, `longBox` for the quotients, and the two reads at
`Division.readType`). -/
def Division.temporaries (op : Division) (pointer : Clight.CType) (ids : Identifiers)
    (d : DivisionIdentifiers) : List (Clight.Ident × Clight.CType) :=
  [(ids.secondScalarTemporary, uint8Type), (ids.scalarsTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type), (ids.callTemporary, pointer),
    (d.intResult, pointer)] ++
  (if op.euclidean then [(d.intCorrection, signedIntType)] else []) ++
  (if op.quotient then [(d.intBox, pointer)] else []) ++
  [(d.secondInt, signedIntType), (d.firstInt, signedIntType), (ids.resultTemporary, pointer)] ++
  (if op.euclidean then [(d.longCorrection, signedLongType)] else []) ++
  (if op.quotient then [(d.longBox, pointer)] else []) ++
  [(ids.secondLongTemporary, op.readType), (ids.firstLongTemporary, op.readType)]

/-- `lean_obj_res lean_int_div(b_lean_obj_arg a1, b_lean_obj_arg a2)`, `lean_int_mod`,
`lean_int_ediv` or `lean_int_emod` (`op`) before `SimplLocals`, with the slow path `big`. -/
def Division.function (op : Division) (pointer : Clight.CType) (ids : Identifiers)
    (d : DivisionIdentifiers) (big : Clight.Ident) : Clight.Function where
  returnType := pointer
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := op.variables d
  temporaries := op.temporaries pointer ids d
  body := op.statement pointer ids d big (.variable ids.first pointer)
    (.variable ids.second pointer)

/-- The identifiers of the division functions in `context` (`UIntHeaderClight.identifierOf`):
those of `NatCompareClight.scalarToIntName` and `lean_int_to_int`, of the locals `v1`, `v2`, `q`
and `r` and their 32-bit copies `v1__1`, `v2__1`, `q__1` and `r__1`, and of the temporaries
`lean_header_temporary_long_box`, `lean_header_temporary_long_correction`,
`lean_header_temporary_first_int`, `lean_header_temporary_second_int`,
`lean_header_temporary_int_box`, `lean_header_temporary_int_correction` and
`lean_header_temporary_int_result`, in the order of the fields. The Euclidean functions name
their locals `n`, `d`, `q` and `r` in `lean.h`; one set of names serves all four, since the
locals of a function only need to be distinct (`Division.variables`). -/
def divisionIdentifiersOf (context : ToClight.Context) : DivisionIdentifiers :=
  let ident := UIntHeaderClight.identifierOf context
  ⟨ident NatCompareClight.scalarToIntName, ident "lean_int_to_int", ident "v1", ident "v2",
    ident "q", ident "r", ident "v1__1", ident "v2__1", ident "q__1", ident "r__1",
    ident "lean_header_temporary_long_box", ident "lean_header_temporary_long_correction",
    ident "lean_header_temporary_first_int", ident "lean_header_temporary_second_int",
    ident "lean_header_temporary_int_box", ident "lean_header_temporary_int_correction",
    ident "lean_header_temporary_int_result"⟩

/-- The `Int` functions of `lean.h` with a fast path on tagged words: `lean_int_neg`, the binary
operations `lean_int_add`, `lean_int_sub` and `lean_int_mul`, and the division functions
`lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod` (`Division`). -/
inductive Kind
  | neg
  | binary (operation : Operation)
  | division (op : Division)
  deriving DecidableEq, Repr

/-- The kinds that the lowering defines, `lean_int_neg` first: the four functions of the fast path
of `IntArithDefinitions`, the quotients `lean_int_div` and `lean_int_ediv`, and last the
remainders `lean_int_mod` and `lean_int_emod`, which return their first argument itself on a zero
divisor (`Kind.builds`). -/
def Kind.all : List Kind :=
  [.neg, .binary .add, .binary .sub, .binary .mul, .division .tdiv, .division .ediv,
    .division .tmod, .division .emod]

/-- The C symbol of a kind. -/
def Kind.symbol : Kind → String
  | .neg => negName
  | .binary operation => operation.symbol
  | .division op => op.symbol

/-- The C symbol of the big slow path of a kind. -/
def Kind.bigName : Kind → String
  | .neg => bigNegName
  | .binary operation => operation.bigName
  | .division op => op.bigName

/-- The parameter types of a kind and of its slow path at the object pointer `pointer`. -/
def Kind.parameters (pointer : Clight.CType) : Kind → List Clight.CType
  | .neg => [pointer]
  | .binary _ => [pointer, pointer]
  | .division _ => [pointer, pointer]

/-- Whether the function of a kind calls `lean_scalar_to_int`: the division functions, in the
32-bit branch and, for the quotients, in the 64-bit branch. -/
def Kind.callsScalarToInt : Kind → Bool
  | .division _ => true
  | .neg | .binary _ => false

/-- Whether every call of the function of a kind builds its result: all but the remainders, which
return their first argument itself when the second is the tagged zero (`Division.quotient`). -/
def Kind.builds : Kind → Bool
  | .division op => op.quotient
  | .neg | .binary _ => true

/-- The Clight1 function of a kind at `pointer`, `ids`, the division identifiers `d` and the slow
path `big`. -/
def Kind.function (pointer : Clight.CType) (ids : Identifiers) (d : DivisionIdentifiers)
    (big : Clight.Ident) : Kind → Clight.Function
  | .neg => clight1IntNegFunction pointer ids big
  | .binary operation => clight1IntBinaryFunction operation pointer ids big
  | .division op => op.function pointer ids d big

/-- The definitions of `kind` in `context`: the external slow path (`bigExternal`) and the Clight1
function `kind.function` over `ids`, `divisionIdentifiersOf context` and
`ToClight.pointerType context.leanObjectType`. -/
def kindDefinitions (context : ToClight.Context) (ids : Identifiers) (kind : Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let pointer := ToClight.pointerType context.leanObjectType
  let symbol ← UIntHeaderClight.identifierIn context kind.symbol
  let big ← UIntHeaderClight.identifierIn context kind.bigName
  pure [(big, .function (.external (bigExternal context kind.bigName (kind.parameters pointer))
      (kind.parameters pointer) pointer Clight.defaultCallingConvention)),
    (symbol, .function (.internal
      (kind.function pointer ids (divisionIdentifiersOf context) big)))]

/-- The table body of `lean_scalar_to_int64` (`OfNatClight.scalarToInt64Definition`) in
`context` when `scalarToInt64`, none otherwise. -/
def scalarToInt64Definitions (context : ToClight.Context) (scalarToInt64 : Bool) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) :=
  if scalarToInt64 then
    (fun body => [body]) <$>
      UIntHeaderClight.headerDefinition context OfNatClight.scalarToInt64Definition
  else pure []

/-- The definitions of the kinds `selected` in `context`: none when `selected` is empty;
otherwise the adapted external `lean_is_scalar` (`AdaptedHeader.isScalarFundef`) when
`isScalar`, `scalarToInt64Definitions`, the external `lean_big_int64_to_int` and the Clight1
`lean_int64_to_int` (`clight1Int64ToIntFunction`) when `int64ToInt`, the Clight1
`lean_scalar_to_int` (`NatCompareClight.clight1ScalarToIntFunction` at the identifiers of
`NatCompareClight.unboxName`, `NatCompareClight.firstName` and
`NatCompareClight.callTemporaryName`, as `NatCompareClight.scalarToIntDefinitions` defines it)
when `scalarToInt`, then `kindDefinitions` of each kind in order, over `identifiersIn context`. -/
def definitionsIn (context : ToClight.Context) :
    List Kind → Bool → Bool → Bool → Bool → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | [], _, _, _, _ => pure []
  | selected@(_ :: _), isScalar, scalarToInt64, int64ToInt, scalarToInt => do
    let ids ← identifiersIn context
    let scalarToInt64Body ← scalarToInt64Definitions context scalarToInt64
    let definitions ← selected.mapM (kindDefinitions context ids)
    let pointer := ToClight.pointerType context.leanObjectType
    let ident := UIntHeaderClight.identifierOf context
    pure ((if isScalar then [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer))]
        else []) ++ scalarToInt64Body ++
      (if int64ToInt then
        [(ids.bigInt64ToInt, .function (.external
            (bigExternal context bigInt64ToIntName [signedLongType]) [signedLongType] pointer
            Clight.defaultCallingConvention)),
          (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction pointer ids)))]
        else []) ++
      (if scalarToInt then
        [(ident NatCompareClight.scalarToIntName, .function (.internal
          (NatCompareClight.clight1ScalarToIntFunction pointer (ident NatCompareClight.unboxName)
            (ident NatCompareClight.firstName) (ident NatCompareClight.callTemporaryName))))]
        else []) ++ definitions.flatten)

/-- The C symbols that `definitionsIn` defines for `selected` and the flags: none when
`selected` is empty; otherwise `lean_is_scalar` when `isScalar`, `lean_scalar_to_int64` when
`scalarToInt64`, `lean_big_int64_to_int` and `lean_int64_to_int` when `int64ToInt`,
`lean_scalar_to_int` when `scalarToInt`, then the slow path and the symbol of each kind. -/
def symbolsOf : List Kind → Bool → Bool → Bool → Bool → List String
  | [], _, _, _, _ => []
  | selected@(_ :: _), isScalar, scalarToInt64, int64ToInt, scalarToInt =>
    (if isScalar then [NatCompareClight.isScalarName] else []) ++
      (if scalarToInt64 then [NatCompareClight.scalarToInt64Name] else []) ++
      (if int64ToInt then [bigInt64ToIntName, int64ToIntName] else []) ++
      (if scalarToInt then [NatCompareClight.scalarToIntName] else []) ++
      selected.flatMap fun kind => [kind.bigName, kind.symbol]

end CertiLean.EmitC.IntArithClight
