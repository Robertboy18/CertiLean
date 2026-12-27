/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.IntArithDefinitions

/-!
# The Clight bodies of `lean_int64_to_int_sint` and `lean_isize_to_int`

`lean.h` (Lean 4.37.0, lines 2945-2948 and 3087-3090) converts an `Int64` and an `ISize` to `Int`
through `lean_int64_to_int`:

```c
static inline lean_obj_res lean_int64_to_int_sint(uint64_t a) {
    int64_t arg = (int64_t)a;
    return lean_int64_to_int(arg);
}

static inline lean_obj_res lean_isize_to_int(size_t a) {
    ptrdiff_t arg = (ptrdiff_t)a;
    return lean_int64_to_int((int64_t)arg);
}
```

On LP64 `uint64_t` and `size_t` are `unsigned long`, and `int64_t` and `ptrdiff_t` are `long`, so
the two functions differ only in the cast of the argument of the call.
`IntArithClight.clight1LongToIntFunction` is both functions before `SimplLocals`, in the form
of `IntArithClight.clight1IntToIntFunction` (`lean_int8_to_int` to `lean_int32_to_int`): the
parameter `a` (`Identifiers.argument`) and the local `arg` live in memory, and `_t'1`
(`Identifiers.resultTemporary`) holds the result of `lean_int64_to_int`. For the first one clightgen
3.18 gives the same statements after `SimplLocals` (`Sset _arg (Ecast (Etempvar _a tulong) tlong)`,
then the call of `lean_int64_to_int` on `Etempvar _arg tlong` into `_t'1` and its `return`).

Unlike `lean_int8_to_int` to `lean_int32_to_int`, the `Int` of a word of 64 bits need not be small:
on a value outside `LEAN_MIN_SMALL_INT` to `LEAN_MAX_SMALL_INT`, `lean_int64_to_int` calls the
runtime's `lean_big_int64_to_int` (`LEAN_EXPORT`, lean.h:1943). The Clight proof
`IntArithBig.longToInt_callReturn` covers both branches. The five
signed conversions share one declaration of `lean_int64_to_int` and its helper.
-/

@[expose] public section

namespace CertiLean.EmitC.IntArithClight

open CertiLean.CompCert.V318

/-- The argument of the call of `lean_int64_to_int`: the local `arg` of type `long`, with a cast to
`int64_t` in `lean_isize_to_int` (`widen`) and without one in `lean_int64_to_int_sint`. -/
def longArgument (widen : Bool) (arg : Clight.Ident) : Clight.Expr :=
  if widen then .cast (.variable arg signedLongType) signedLongType
  else .variable arg signedLongType

/-- The Clight1 function `lean_int64_to_int_sint` (lean.h:2945-2948), or `lean_isize_to_int`
(lean.h:3087-3090) when `widen`, at the object pointer `pointer`, `ids` and the local `arg`: the
parameter `a` (`ids.argument`) of type `unsigned long`, the local `arg` of type `long`, which gets
`(long)a`, and the result `_t'1` (`ids.resultTemporary`) of the call of `lean_int64_to_int` on
`longArgument`, returned (`returnCall`). -/
def clight1LongToIntFunction (widen : Bool) (pointer : Clight.CType) (ids : Identifiers)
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
      [longArgument widen arg])

/-- The narrow conversions return tagged integers. The two of 64 bits
also reach the MPZ branch. -/
inductive ToInt
  | narrow (signed : Signed)
  | int64
  | isize

/-- The header definition needed for a conversion. -/
def ToInt.symbol : ToInt → String
  | .narrow signed => signed.symbol
  | .int64 => "lean_int64_to_int_sint"
  | .isize => "lean_isize_to_int"

/-- All supported signed conversions, in the order used by the lowering. -/
def ToInt.all : List ToInt := Signed.all.map .narrow ++ [.int64, .isize]

/-- A narrow conversion promotes the local to `int64_t`. The conversions of 64 bits
already have a signed long local. -/
def ToInt.function (op : ToInt) (pointer : Clight.CType) (ids : Identifiers)
    (arg : Clight.Ident) : Clight.Function :=
  match op with
  | .narrow signed => clight1IntToIntFunction signed pointer ids arg
  | .int64 => clight1LongToIntFunction false pointer ids arg
  | .isize => clight1LongToIntFunction true pointer ids arg

/-- Build a single conversion at the identifiers of the translation unit. -/
def toIntDefinition (context : ToClight.Context) (ids : Identifiers) (op : ToInt) :
    ToClight.Result (Clight.Ident × Clight.GlobDef) := do
  let symbol ← UIntHeaderClight.identifierIn context op.symbol
  let arg ← UIntHeaderClight.identifierIn context toIntVariableName
  pure (symbol, .function (.internal
    (op.function (ToClight.pointerType context.leanObjectType) ids arg)))

/-- The definitions of the conversions `selected` in `context`: none when `selected` is empty;
otherwise the external `lean_big_int64_to_int` and the Clight1 `lean_int64_to_int`
(`clight1Int64ToIntFunction`) when `int64ToInt`, then `toIntDefinition` of each conversion in
order, over `identifiersIn context`. -/
def toIntDefinitionsIn (context : ToClight.Context) :
    List ToInt → Bool → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | [], _ => pure []
  | selected@(_ :: _), int64ToInt => do
    let ids ← identifiersIn context
    let definitions ← selected.mapM (toIntDefinition context ids)
    let pointer := ToClight.pointerType context.leanObjectType
    pure ((if int64ToInt then
        [(ids.bigInt64ToInt, .function (.external
            (bigExternal context bigInt64ToIntName [signedLongType]) [signedLongType] pointer
            Clight.defaultCallingConvention)),
          (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction pointer ids)))]
        else []) ++ definitions)

/-- The C symbols that `toIntDefinitionsIn` defines for `selected` and the flag: none when
`selected` is empty; otherwise `lean_big_int64_to_int` and `lean_int64_to_int` when
`int64ToInt`, then the symbol of each conversion. -/
def toIntSymbolsOf : List ToInt → Bool → List String
  | [], _ => []
  | selected@(_ :: _), int64ToInt =>
    (if int64ToInt then [bigInt64ToIntName, int64ToIntName] else []) ++
      selected.map (·.symbol)

end CertiLean.EmitC.IntArithClight
