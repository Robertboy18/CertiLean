/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntDivDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.ArithDefinitions

/-!
# The definitions of the exact quotients of `lean.h` in a lowered unit

`lean_nat_div_exact` and `lean_int_div_exact` (lean.h:1780-1792, :2052-2074, Lean 4.37.0), the C
functions of `Nat.divExact` and `Int.divExact`, are `static inline` in `lean.h`. Their texts are
those of `lean_nat_div` and `lean_int_div` (lean.h:1767-1778, :2028-2050) with the slow paths
`lean_nat_big_div_exact` and `lean_int_big_div_exact` (lean.h:1696, :1930) in place of
`lean_nat_big_div` and `lean_int_big_div`. So their Clight1 bodies are
`NatArithClight.Division.div.function` and `IntArithClight.Division.tdiv.function` at the
identifier of the exact slow path (`Kind.functionIn`). `kindDefinitions` gives, for each, the
external slow path, as `ToClight.lowerFunctionDeclaration` lowers its prototype, and the Clight1
body over the identifiers of its C names in the context. The bodies also call `lean_is_scalar`,
`lean_unbox` and `lean_box`, and the body of `lean_int_div_exact` also `lean_scalar_to_int`,
`lean_int64_to_int` and `lean_big_int64_to_int`. `definitionsIn` adds, before the kinds, those of
these functions that no earlier part of the unit defines (by its flags); `lean_unbox` and
`lean_box` come from the header.
-/

@[expose] public section

namespace CertiLean.EmitC.DivExactClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The exact quotients of `lean.h` with a Clight1 body: `lean_nat_div_exact` (`nat`) and
`lean_int_div_exact` (`int`). -/
inductive Kind
  | nat
  | int
  deriving DecidableEq, Repr

/-- The kinds in the order of their selection. -/
def Kind.all : List Kind := [.nat, .int]

/-- Whether the body of a kind calls `lean_scalar_to_int`, `lean_int64_to_int` and
`lean_big_int64_to_int`: the body of `.int`. -/
def Kind.isInt : Kind → Bool
  | .nat => false
  | .int => true

/-- The C symbol of a kind. -/
def Kind.symbol : Kind → String
  | .nat => "lean_nat_div_exact"
  | .int => "lean_int_div_exact"

/-- The C symbol of the slow path of a kind. -/
def Kind.bigName : Kind → String
  | .nat => "lean_nat_big_div_exact"
  | .int => "lean_int_big_div_exact"

/-- The Clight1 function of a kind in `context`, at `ToClight.pointerType context.leanObjectType`
and the identifier `big` of its slow path: for `.nat` the body of `lean_nat_div`
(`NatArithClight.Division.div.function`) over the identifiers of
`NatArithClight.subIdentifiersIn context .div` with `big` as the slow path, for `.int` the body of
`lean_int_div` (`IntArithClight.Division.tdiv.function`) over the identifiers of
`IntArithClight.identifiersIn context` and `IntArithClight.divisionIdentifiersOf context`. -/
def Kind.functionIn (context : ToClight.Context) (big : Clight.Ident) :
    Kind → ToClight.Result Clight.Function
  | .nat => do
    let ids ← NatArithClight.subIdentifiersIn context .div
    pure (NatArithClight.Division.div.function (ToClight.pointerType context.leanObjectType)
      { ids with big := big })
  | .int => do
    pure (IntArithClight.Division.tdiv.function (ToClight.pointerType context.leanObjectType)
      (← IntArithClight.identifiersIn context) (IntArithClight.divisionIdentifiersOf context) big)

/-- The definitions of `kind` in `context`: the external slow path at
`lean_object * (lean_object *, lean_object *)` (`IntArithClight.bigExternal`), then the Clight1
function `kind.functionIn context` at the identifier of `kind.symbol`. -/
def kindDefinitions (context : ToClight.Context) (kind : Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let pointer := ToClight.pointerType context.leanObjectType
  let symbol ← UIntHeaderClight.identifierIn context kind.symbol
  let big ← UIntHeaderClight.identifierIn context kind.bigName
  let function ← kind.functionIn context big
  pure [(big, .function (.external
      (IntArithClight.bigExternal context kind.bigName [pointer, pointer])
      [pointer, pointer] pointer Clight.defaultCallingConvention)),
    (symbol, .function (.internal function))]

/-- The definitions of the kinds `selected` in `context`: none when `selected` is empty;
otherwise the adapted external `lean_is_scalar` (`AdaptedHeader.isScalarFundef`) when `isScalar`,
the external `lean_big_int64_to_int` and the Clight1 `lean_int64_to_int`
(`IntArithClight.clight1Int64ToIntFunction`) when `int64ToInt`, the Clight1 `lean_scalar_to_int`
(`NatCompareClight.clight1ScalarToIntFunction`) when `scalarToInt`, as
`IntArithClight.definitionsIn` gives them, then `kindDefinitions` of each kind in order. -/
def definitionsIn (context : ToClight.Context) :
    List Kind → Bool → Bool → Bool → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | [], _, _, _ => pure []
  | selected@(_ :: _), isScalar, int64ToInt, scalarToInt => do
    let ids ← IntArithClight.identifiersIn context
    let definitions ← selected.mapM (kindDefinitions context)
    let pointer := ToClight.pointerType context.leanObjectType
    let ident := UIntHeaderClight.identifierOf context
    pure ((if isScalar then [(ids.isScalar, .function (AdaptedHeader.isScalarFundef pointer))]
        else []) ++
      (if int64ToInt then
        [(ids.bigInt64ToInt, .function (.external
            (IntArithClight.bigExternal context IntArithClight.bigInt64ToIntName
              [ScalarClight.signedLongType])
            [ScalarClight.signedLongType] pointer Clight.defaultCallingConvention)),
          (ids.int64ToInt, .function (.internal
            (IntArithClight.clight1Int64ToIntFunction pointer ids)))]
        else []) ++
      (if scalarToInt then
        [(ident NatCompareClight.scalarToIntName, .function (.internal
          (NatCompareClight.clight1ScalarToIntFunction pointer (ident NatCompareClight.unboxName)
            (ident NatCompareClight.firstName) (ident NatCompareClight.callTemporaryName))))]
        else []) ++ definitions.flatten)

/-- The C symbols that `definitionsIn` defines for `selected` and the flags: none when `selected`
is empty; otherwise `lean_is_scalar` when `isScalar`, `lean_big_int64_to_int` and
`lean_int64_to_int` when `int64ToInt`, `lean_scalar_to_int` when `scalarToInt`, then the slow path
and the symbol of each kind. -/
def symbolsOf : List Kind → Bool → Bool → Bool → List String
  | [], _, _, _ => []
  | selected@(_ :: _), isScalar, int64ToInt, scalarToInt =>
    (if isScalar then [NatCompareClight.isScalarName] else []) ++
      (if int64ToInt then [IntArithClight.bigInt64ToIntName, IntArithClight.int64ToIntName]
        else []) ++
      (if scalarToInt then [NatCompareClight.scalarToIntName] else []) ++
      selected.flatMap fun kind => [kind.bigName, kind.symbol]

end CertiLean.EmitC.DivExactClight
