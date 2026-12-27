/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.UIntDefinitions
public import CertiLean.Runtime.Header.IsScalar

/-!
# The Clight bodies of the `Nat` comparisons and of the `Int` comparisons

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header functions behind the externs
`Nat.decEq`, `Nat.decLt` and `Nat.decLe` (lean.h:1807-1851) and `Int.decEq`, `Int.decLt` and
`Int.decLe` (`lean_int_dec_eq`, `lean_int_dec_lt`, `lean_int_dec_le`, lean.h:2175-2201,
:2222-2226), with the adapted
`lean_is_scalar` declaration (`AdaptedHeader.isScalarFundef`) and `LEAN_LIKELY(x)` read as `(x)`,
as CompCert preprocesses it. This module holds definitions only; `Runtime.Header.NatCompare`
states their executions.

* `compareFunction fastPath operation`: `lean_nat_eq`, `lean_nat_lt` and `lean_nat_le` at
  `fastPath = .word` and `operation = .equal`, `.less` and `.lessEqual` after `SimplLocals`;
  `lean_int_eq` at `.word` and `.equal`; `lean_int_lt` and `lean_int_le` at `.int` and `.less`,
  `.lessEqual`. If `lean_is_scalar(a1) && lean_is_scalar(a2)`, the function returns `a1 op a2`
  on the two pointers (`.word`), or `op` on the two `int`s of `lean_scalar_to_int(a1)` and
  `lean_scalar_to_int(a2)` (`.int`, `fastStatement`); otherwise it returns the result of the
  external slow path, such as `lean_nat_big_eq` or `lean_int_big_lt` (`bigFundef`);
* `clight1ScalarToIntFunction`: `lean_scalar_to_int` (lean.h:1969-1975) before `SimplLocals`,
  which calls the header's `lean_unbox` when `sizeof(void *) == 8` and returns its result cast
  to `unsigned`, then to `int`;
* `decFunction`: `lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le` after
  `SimplLocals`, which return the `bool` result of the comparison as `uint8_t`;
* `clight1CompareFunction` and `clight1DecFunction`: the same functions before `SimplLocals`,
  whose bodies read both parameters from memory (`.variable`).

`SimplExpr` translates the two branches of the `if` before its condition, so `_t'1`
(`callTemporary`) is the slow-path result; `_t'2`, `_t'3` and `_t'4` hold `lean_is_scalar(a1)`,
the `&&` and `lean_is_scalar(a2)`. In `lean_int_lt` and `lean_int_le` CompCert numbers the two
`int` results of `lean_scalar_to_int` first: its `_t'1` and `_t'2` are `firstIntTemporary` and
`secondIntTemporary`, and its `_t'3` to `_t'6` are the four temporaries above. The `skip`s of
`SimplExpr`'s `makeseq`, which the exporters do not print, are kept (`Clight.Statement.makeSeq`).
`lean_scalar_to_int` takes its parameter at the identifier of `a1` and its temporary at that of
`_t'1`, renamed from CompCert's `a` and `_t'1`.

`definitionsIn context selected` is what `ToClight.lowerTranslationUnit` adds to a unit that
declares the `dec` wrappers of the comparisons `selected` (`ToClight.natCompareBodies`): nothing
when `selected` is empty, and otherwise the adapted external `lean_is_scalar`, then
`lean_scalar_to_int` when a comparison of `selected` has the fast path `.int`, then for each
comparison the external slow path, the comparison and its `dec` wrapper, over the
identifiers that `context` gives the names of `lean.h` (`identifiersIn`). The unit does not
define or declare `lean_unbox`: `lean_scalar_to_int` calls the header's.
-/

@[expose] public section

namespace CertiLean.EmitC.NatCompareClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type)

/-- The identifiers of one comparison of the slice and of its `dec` wrapper. -/
structure Identifiers where
  /-- `lean_is_scalar`. -/
  isScalar : Clight.Ident
  /-- The slow path, such as `lean_nat_big_eq` or `lean_int_big_lt`. -/
  big : Clight.Ident
  /-- The comparison, such as `lean_nat_eq` or `lean_int_lt`. -/
  compare : Clight.Ident
  /-- The parameter `a1`. -/
  first : Clight.Ident
  /-- The parameter `a2`. -/
  second : Clight.Ident
  /-- `_t'1`: the result of `lean_nat_big_*` in the comparison, and of the comparison in the
  wrapper. -/
  callTemporary : Clight.Ident
  /-- `_t'2`: the result of `lean_is_scalar(a1)`. -/
  firstScalarTemporary : Clight.Ident
  /-- `_t'3`: the value of `lean_is_scalar(a1) && lean_is_scalar(a2)`. -/
  bothTemporary : Clight.Ident
  /-- `_t'4`: the result of `lean_is_scalar(a2)`. -/
  secondScalarTemporary : Clight.Ident
  /-- `lean_scalar_to_int`. -/
  scalarToInt : Clight.Ident
  /-- `lean_unbox`, which the header defines or declares. -/
  unbox : Clight.Ident
  /-- The result of `lean_scalar_to_int(a1)` in `lean_int_lt` and `lean_int_le`. -/
  firstIntTemporary : Clight.Ident
  /-- The result of `lean_scalar_to_int(a2)` in `lean_int_lt` and `lean_int_le`. -/
  secondIntTemporary : Clight.Ident

/-- `uint8_t (lean_object *)`, the type of `lean_is_scalar`. -/
def isScalarType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] uint8Type Clight.defaultCallingConvention

/-- `result (lean_object *, lean_object *)`. -/
def binaryType (pointer result : Clight.CType) : Clight.CType :=
  .function [pointer, pointer] result Clight.defaultCallingConvention

/-- `lean_is_scalar(argument)` into `temporary`, where `isScalar` is the identifier of
`lean_is_scalar` (the comparisons here, the `Int` arithmetic of `IntArithClight`). -/
def isScalarCall (pointer : Clight.CType) (isScalar temporary : Clight.Ident)
    (argument : Clight.Expr) : Clight.Statement :=
  .call (some temporary) (.variable isScalar (isScalarType pointer)) [argument]

/-- The fast path of a comparison on two tagged words: `op` on the two words (`lean_nat_eq`,
`lean_nat_lt`, `lean_nat_le`, `lean_int_eq`), or on the two `int`s of `lean_scalar_to_int`
(`lean_int_lt`, `lean_int_le`). -/
inductive FastPath
  | word
  | int

/-- Whether the fast path is `.int`. -/
def FastPath.isInt : FastPath → Bool
  | .word => false
  | .int => true

/-- `int (lean_object *)`, the type of `lean_scalar_to_int`. -/
def scalarToIntType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] signedIntType Clight.defaultCallingConvention

/-- `size_t (lean_object *)`, the type of `lean_unbox`. -/
def unboxType (pointer : Clight.CType) : Clight.CType :=
  .function [pointer] ScalarClight.uint64Type Clight.defaultCallingConvention

/-- `lean_scalar_to_int(argument)` into `temporary`. -/
def scalarToIntCall (pointer : Clight.CType) (ids : Identifiers) (temporary : Clight.Ident)
    (argument : Clight.Expr) : Clight.Statement :=
  .call (some temporary) (.variable ids.scalarToInt (scalarToIntType pointer)) [argument]

/-- The `then` branch of a comparison on the reads `first` and `second` of the parameters:
`return a1 op a2;` (`.word`), or `return lean_scalar_to_int(a1) op lean_scalar_to_int(a2);`
(`.int`), each a `makeseq` of the calls before the `return`. -/
def fastStatement : FastPath → Clight.BinaryOperation → Clight.CType → Identifiers →
    Clight.Expr → Clight.Expr → Clight.Statement
  | .word, operation, _, _, first, second =>
      .sequence (Clight.Statement.makeSeq [])
        (.return (some (.binary operation first second signedIntType)))
  | .int, operation, pointer, ids, first, second =>
      .sequence
        (Clight.Statement.makeSeq [
          scalarToIntCall pointer ids ids.firstIntTemporary first,
          scalarToIntCall pointer ids ids.secondIntTemporary second])
        (.return (some (.binary operation (.tempVariable ids.firstIntTemporary signedIntType)
          (.tempVariable ids.secondIntTemporary signedIntType) signedIntType)))

/-- The body of `lean_nat_eq`, `lean_nat_lt`, `lean_nat_le`, `lean_int_eq`, `lean_int_lt` or
`lean_int_le` over the reads `first` and `second` of the parameters. -/
def compareStatement (fastPath : FastPath) (operation : Clight.BinaryOperation)
    (pointer : Clight.CType) (ids : Identifiers) (first second : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      isScalarCall pointer ids.isScalar ids.firstScalarTemporary first,
      .ifThenElse (.tempVariable ids.firstScalarTemporary uint8Type)
        (Clight.Statement.makeSeq [
          isScalarCall pointer ids.isScalar ids.secondScalarTemporary second,
          .setTemp ids.bothTemporary
            (.cast (.tempVariable ids.secondScalarTemporary uint8Type) boolType)])
        (.setTemp ids.bothTemporary ScalarClight.zero)])
    (.ifThenElse (.tempVariable ids.bothTemporary signedIntType)
      (fastStatement fastPath operation pointer ids first second)
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some ids.callTemporary) (.variable ids.big (binaryType pointer boolType))
            [first, second]])
        (.return (some (.tempVariable ids.callTemporary boolType)))))

/-- The body of `lean_nat_dec_eq`, `lean_nat_dec_lt` or `lean_nat_dec_le` over the reads
`first` and `second` of the parameters. -/
def decStatement (pointer : Clight.CType) (ids : Identifiers) (first second : Clight.Expr) :
    Clight.Statement :=
  .sequence
    (Clight.Statement.makeSeq [
      .call (some ids.callTemporary) (.variable ids.compare (binaryType pointer boolType))
        [first, second]])
    (.return (some (.tempVariable ids.callTemporary boolType)))

/-- The two `lean_object *` parameters `a1` and `a2`. -/
def parameters (pointer : Clight.CType) (ids : Identifiers) :
    List (Clight.Ident × Clight.CType) :=
  [(ids.first, pointer), (ids.second, pointer)]

/-- The temporaries of the comparison of `fastPath`, newest first, as in `fn_temps`: those of the
`&&` and of the slow-path result, then for `.int` the two `int` results of `lean_scalar_to_int`.
-/
def compareTemporaries (fastPath : FastPath) (ids : Identifiers) :
    List (Clight.Ident × Clight.CType) :=
  [(ids.secondScalarTemporary, uint8Type),
    (ids.bothTemporary, signedIntType),
    (ids.firstScalarTemporary, uint8Type),
    (ids.callTemporary, boolType)] ++
  match fastPath with
  | .word => []
  | .int => [(ids.secondIntTemporary, signedIntType), (ids.firstIntTemporary, signedIntType)]

/-- `bool lean_nat_eq(b_lean_obj_arg a1, b_lean_obj_arg a2)` (or `lt`, `le`, and the `Int`
comparisons) after `SimplLocals`, with its temporaries newest first, as in `fn_temps`. -/
def compareFunction (fastPath : FastPath) (operation : Clight.BinaryOperation)
    (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := parameters pointer ids
  variables := []
  temporaries := compareTemporaries fastPath ids
  body := compareStatement fastPath operation pointer ids
    (.tempVariable ids.first pointer) (.tempVariable ids.second pointer)

/-- `uint8_t lean_nat_dec_eq(b_lean_obj_arg a1, b_lean_obj_arg a2)` (or `lt`, `le`) after
`SimplLocals`. -/
def decFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := parameters pointer ids
  variables := []
  temporaries := [(ids.callTemporary, boolType)]
  body := decStatement pointer ids
    (.tempVariable ids.first pointer) (.tempVariable ids.second pointer)

/-- The external `lean_nat_big_*` at `bool (lean_object *, lean_object *)`. -/
def bigFundef (pointer : Clight.CType) (big : Clight.ExternalFunction) : Clight.Fundef :=
  .external big [pointer, pointer] boolType Clight.defaultCallingConvention

/-- `compareFunction` before `SimplLocals`: no source local is lifted, so the temporaries are
those of `compareFunction`, and the body reads both parameters from memory. -/
def clight1CompareFunction (fastPath : FastPath) (operation : Clight.BinaryOperation)
    (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := parameters pointer ids
  variables := []
  temporaries := (compareFunction fastPath operation pointer ids).temporaries
  body := compareStatement fastPath operation pointer ids
    (.variable ids.first pointer) (.variable ids.second pointer)

/-- `decFunction` before `SimplLocals`: no source local is lifted, so the temporaries are those
of `decFunction`, and the body reads both parameters from memory. -/
def clight1DecFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := parameters pointer ids
  variables := []
  temporaries := (decFunction pointer ids).temporaries
  body := decStatement pointer ids (.variable ids.first pointer) (.variable ids.second pointer)

/-- `sizeof(void *) == 8`, the condition of `lean_scalar_to_int`. -/
def wordSizeTest : Clight.Expr :=
  .binary .equal (.sizeOf (.pointer .void Clight.noAttr) ScalarClight.uint64Type)
    (.constInt (UInt32.ofNat 8) signedIntType) signedIntType

/-- The body of `lean_scalar_to_int` over the read `argument` of its parameter, with the result
of `lean_unbox` in `temporary`: `return (int)(unsigned)lean_unbox(a);` when
`sizeof(void *) == 8`, otherwise `return ((int)(size_t)a) >> 1;`. -/
def scalarToIntStatement (pointer : Clight.CType) (unbox temporary : Clight.Ident)
    (argument : Clight.Expr) : Clight.Statement :=
  .sequence (Clight.Statement.makeSeq [])
    (.ifThenElse wordSizeTest
      (.sequence
        (Clight.Statement.makeSeq [
          .call (some temporary) (.variable unbox (unboxType pointer)) [argument]])
        (.return (some (.cast
          (.cast (.tempVariable temporary ScalarClight.uint64Type) ScalarClight.uint32Type)
          signedIntType))))
      (.sequence (Clight.Statement.makeSeq [])
        (.return (some (.binary .shiftRight
          (.cast (.cast argument ScalarClight.uint64Type) signedIntType)
          (.constInt (UInt32.ofNat 1) signedIntType) signedIntType)))))

/-- `int lean_scalar_to_int(b_lean_obj_arg a)` before `SimplLocals`, at the parameter `first`
and the temporary `temporary` of type `size_t`, calling `lean_unbox` at `unbox`; the body reads
the parameter from memory. At the return type `returnType = long long`, it is
`int64_t lean_scalar_to_int64(b_lean_obj_arg a)` (lean.h:1961), whose body is the same: its
`return` converts the `int` result to `int64_t`. -/
def clight1ScalarToIntFunction (pointer : Clight.CType) (unbox first temporary : Clight.Ident)
    (returnType : Clight.CType := signedIntType) : Clight.Function where
  returnType := returnType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(first, pointer)]
  variables := []
  temporaries := [(temporary, ScalarClight.uint64Type)]
  body := scalarToIntStatement pointer unbox temporary (.variable first pointer)

/-! ## The definitions in a lowering context -/

/-- One comparison of `lean.h` with a fast path on two tagged words: the operation and the kind
of its fast path and the C symbols of its `dec` wrapper, of the comparison and of its big-number
slow path. -/
structure Comparison where
  /-- `==`, `<` or `<=`. -/
  operation : Clight.BinaryOperation
  /-- `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le` or an `Int` wrapper such as
  `lean_int_dec_lt`. -/
  dec : String
  /-- `lean_nat_eq`, `lean_nat_lt`, `lean_nat_le` or an `Int` comparison such as
  `lean_int_lt`. -/
  compare : String
  /-- `lean_nat_big_eq`, `lean_nat_big_lt`, `lean_nat_big_le` or an `Int` slow path such as
  `lean_int_big_lt`. -/
  big : String
  /-- The fast path: on the two words, or on the two `int`s of `lean_scalar_to_int`. -/
  fastPath : FastPath

/-- The three `Nat` comparisons of lean.h:1807-1851, in the order `eq`, `lt`, `le`, then the
`Int` equality of lean.h:2175-2181, :2222, then the `Int` orders of lean.h:2187-2201,
:2224-2226. -/
def comparisons : List Comparison := [
  ⟨.equal, "lean_nat_dec_eq", "lean_nat_eq", "lean_nat_big_eq", .word⟩,
  ⟨.less, "lean_nat_dec_lt", "lean_nat_lt", "lean_nat_big_lt", .word⟩,
  ⟨.lessEqual, "lean_nat_dec_le", "lean_nat_le", "lean_nat_big_le", .word⟩,
  ⟨.equal, "lean_int_dec_eq", "lean_int_eq", "lean_int_big_eq", .word⟩,
  ⟨.less, "lean_int_dec_lt", "lean_int_lt", "lean_int_big_lt", .int⟩,
  ⟨.lessEqual, "lean_int_dec_le", "lean_int_le", "lean_int_big_le", .int⟩]

/-- The C symbol of the adapted `lean_is_scalar`. -/
def isScalarName : String := "lean_is_scalar"

/-- The name of the first parameter, `a1` in `lean.h`. -/
def firstName : String := "a1"

/-- The name of the second parameter, `a2` in `lean.h`. -/
def secondName : String := "a2"

/-- The name of `callTemporary`, the temporary of the table bodies
(`UIntHeaderClight.temporaryName`). -/
def callTemporaryName : String := UIntHeaderClight.temporaryName

/-- The name of `firstScalarTemporary`. -/
def firstScalarTemporaryName : String := "lean_header_temporary_first"

/-- The name of `bothTemporary`. -/
def bothTemporaryName : String := "lean_header_temporary_both"

/-- The name of `secondScalarTemporary`. -/
def secondScalarTemporaryName : String := "lean_header_temporary_second"

/-- The C symbol of `lean_scalar_to_int`. -/
def scalarToIntName : String := "lean_scalar_to_int"

/-- The C symbol of `lean_unbox`. -/
def unboxName : String := "lean_unbox"

/-- The C symbol of `lean_scalar_to_int64`. -/
def scalarToInt64Name : String := "lean_scalar_to_int64"

/-- The name of `firstIntTemporary`. -/
def firstIntTemporaryName : String := "lean_header_temporary_first_int"

/-- The name of `secondIntTemporary`. -/
def secondIntTemporaryName : String := "lean_header_temporary_second_int"

/-- The identifiers of `comparison` in `context`: those of `isScalarName`, of its slow path and
comparison symbols, of `firstName` and `secondName`, of the four temporary names, of
`scalarToIntName` and `unboxName`, and of the two `int` temporary names. It fails with
`missingIdentifier` when `context` has no identifier for one of these names. -/
def identifiersIn (context : ToClight.Context) (comparison : Comparison) :
    ToClight.Result Identifiers := do
  let isScalar ← UIntHeaderClight.identifierIn context isScalarName
  let big ← UIntHeaderClight.identifierIn context comparison.big
  let compare ← UIntHeaderClight.identifierIn context comparison.compare
  let first ← UIntHeaderClight.identifierIn context firstName
  let second ← UIntHeaderClight.identifierIn context secondName
  let callTemporary ← UIntHeaderClight.identifierIn context callTemporaryName
  let firstScalarTemporary ← UIntHeaderClight.identifierIn context firstScalarTemporaryName
  let bothTemporary ← UIntHeaderClight.identifierIn context bothTemporaryName
  let secondScalarTemporary ← UIntHeaderClight.identifierIn context secondScalarTemporaryName
  let scalarToInt ← UIntHeaderClight.identifierIn context scalarToIntName
  let unbox ← UIntHeaderClight.identifierIn context unboxName
  let firstIntTemporary ← UIntHeaderClight.identifierIn context firstIntTemporaryName
  let secondIntTemporary ← UIntHeaderClight.identifierIn context secondIntTemporaryName
  pure ⟨isScalar, big, compare, first, second, callTemporary, firstScalarTemporary,
    bothTemporary, secondScalarTemporary, scalarToInt, unbox, firstIntTemporary,
    secondIntTemporary⟩

/-- The external `comparison.big` at `bool (lean_object *, lean_object *)` in `context`, as
`ToClight.lowerFunctionDeclaration` lowers its prototype. -/
def bigExternal (context : ToClight.Context) (comparison : Comparison) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context comparison.big
    (ToClight.externalSignature
      [ToClight.pointerType context.leanObjectType, ToClight.pointerType context.leanObjectType]
      boolType Clight.defaultCallingConvention)

/-- The definitions of `comparison` in `context`: the external slow path, the comparison
`clight1CompareFunction` and its `dec` wrapper `clight1DecFunction`, over
`identifiersIn context comparison` and `ToClight.pointerType context.leanObjectType`. -/
def comparisonDefinitions (context : ToClight.Context) (comparison : Comparison) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let ids ← identifiersIn context comparison
  let dec ← UIntHeaderClight.identifierIn context comparison.dec
  pure [
    (ids.big, .function (bigFundef (ToClight.pointerType context.leanObjectType)
      (bigExternal context comparison))),
    (ids.compare,
      .function (.internal (clight1CompareFunction comparison.fastPath comparison.operation
        (ToClight.pointerType context.leanObjectType) ids))),
    (dec, .function (.internal (clight1DecFunction
      (ToClight.pointerType context.leanObjectType) ids)))]

/-- The definition of `lean_scalar_to_int` in `context` when a comparison of `selected` has the
fast path `.int`, none otherwise: `clight1ScalarToIntFunction` at the identifiers of
`unboxName`, `firstName` and `callTemporaryName`. -/
def scalarToIntDefinitions (context : ToClight.Context) (selected : List Comparison) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) :=
  if selected.any (·.fastPath.isInt) then do
    let scalarToInt ← UIntHeaderClight.identifierIn context scalarToIntName
    let unbox ← UIntHeaderClight.identifierIn context unboxName
    let first ← UIntHeaderClight.identifierIn context firstName
    let temporary ← UIntHeaderClight.identifierIn context callTemporaryName
    pure [(scalarToInt, .function (.internal (clight1ScalarToIntFunction
      (ToClight.pointerType context.leanObjectType) unbox first temporary)))]
  else pure []

/-- The definitions of the comparisons `selected` in `context`: none when `selected` is empty;
otherwise the adapted external `lean_is_scalar` (`AdaptedHeader.isScalarFundef`), then
`scalarToIntDefinitions`, then `comparisonDefinitions` of each comparison in order. -/
def definitionsIn (context : ToClight.Context) :
    List Comparison → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | [] => pure []
  | selected@(_ :: _) => do
    let isScalar ← UIntHeaderClight.identifierIn context isScalarName
    let scalarToInt ← scalarToIntDefinitions context selected
    let definitions ← selected.mapM (comparisonDefinitions context)
    pure ((isScalar,
        .function (AdaptedHeader.isScalarFundef (ToClight.pointerType context.leanObjectType))) ::
      (scalarToInt ++ definitions.flatten))

/-- The C symbols that `definitionsIn` defines for `selected`: none when `selected` is empty;
otherwise `isScalarName`, then `scalarToIntName` when a comparison has the fast path `.int`, then
the slow path, comparison and `dec` symbols of each comparison. -/
def symbolsOf : List Comparison → List String
  | [] => []
  | selected@(_ :: _) =>
    isScalarName :: ((if selected.any (·.fastPath.isInt) then [scalarToIntName] else []) ++
      selected.flatMap fun comparison =>
        [comparison.big, comparison.compare, comparison.dec])

end CertiLean.EmitC.NatCompareClight
