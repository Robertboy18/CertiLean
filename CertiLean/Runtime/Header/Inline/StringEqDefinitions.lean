/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.StringSizeDefinitions

/-!
# The Clight bodies of `lean_string_eq` and `lean_string_dec_eq`

The CompCert 3.18 Clight of the Lean 4.37.0 runtime-header functions behind the extern
`String.decEq`, before `SimplLocals` (the parameters live in memory, `.variable`):

    static inline bool lean_string_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) {
        return s1 == s2 || (lean_string_size(s1) == lean_string_size(s2) &&
          lean_string_eq_cold(s1, s2)); }
    static inline uint8_t lean_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2) {
        return lean_string_eq(s1, s2); }

(lean.h:1561-1563 and 1567), where `lean_string_eq_cold` is the external of the runtime
(lean.h:1560) and `lean_string_size` is `StringSizeClight.sizeFunction`.

`SimplExpr` translates the `||` at the value of `return` into
`if (s1 == s2) _t'1 = 1; else { ... }`, where `_t'1` (`orTemporary`) has the type `int` of the
`||`; the `&&` in the `else` branch sets that same temporary: its condition calls
`lean_string_size` into `_t'2` and `_t'3` (`firstSize`, `secondSize`), its `then` branch calls
`lean_string_eq_cold` into `_t'4` (`coldTemporary`) and sets `_t'1 = (_Bool) _t'4` and then
`_t'1 = (_Bool) _t'1`, and its `else` branch sets `_t'1 = (_Bool) 0`. The function returns `_t'1`.
The temporaries are listed newest first, as in `fn_temps`, and the `skip`s of `SimplExpr`'s
`makeseq`, which the exporters do not print, are kept (`Clight.Statement.makeSeq`).
`lean_string_dec_eq` calls `lean_string_eq` into its own `_t'1` (`decTemporary`) and returns it.
This module holds definitions only; `CertiLean.Contract.Rows.StringEq` states their executions.

* `eqFunction`: `lean_string_eq`, with the condition `sameObject` (`s1 == s2`, a pointer
  comparison), the size calls and comparison (`sizeCalls`, `sameSize`) and the call of the slow
  path (`coldStatement`);
* `decEqFunction`: `lean_string_dec_eq`.
-/

@[expose] public section

namespace CertiLean.EmitC.StringEqClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (boolType signedIntType uint8Type uint64Type)

/-- The identifiers of `lean_string_eq` and `lean_string_dec_eq`, with those of
`lean_string_size` and `lean_to_string` (`StringSizeClight.Identifiers`). -/
structure Identifiers extends StringSizeClight.Identifiers where
  /-- `lean_string_eq`. -/
  eq : Clight.Ident
  /-- `lean_string_eq_cold`. -/
  cold : Clight.Ident
  /-- The parameter `s1`. -/
  first : Clight.Ident
  /-- The parameter `s2`. -/
  second : Clight.Ident
  /-- `_t'1` of `lean_string_eq`: the value of the `||`. -/
  orTemporary : Clight.Ident
  /-- `_t'2` of `lean_string_eq`: `lean_string_size(s1)`. -/
  firstSize : Clight.Ident
  /-- `_t'3` of `lean_string_eq`: `lean_string_size(s2)`. -/
  secondSize : Clight.Ident
  /-- `_t'4` of `lean_string_eq`: `lean_string_eq_cold(s1, s2)`. -/
  coldTemporary : Clight.Ident
  /-- `_t'1` of `lean_string_dec_eq`: `lean_string_eq(s1, s2)`. -/
  decTemporary : Clight.Ident

/-- The two arguments `s1, s2`, read from memory. -/
def arguments (pointer : Clight.CType) (ids : Identifiers) : List Clight.Expr :=
  [.variable ids.first pointer, .variable ids.second pointer]

/-- The pointer comparison `s1 == s2`. -/
def sameObject (pointer : Clight.CType) (ids : Identifiers) : Clight.Expr :=
  .binary .equal (.variable ids.first pointer) (.variable ids.second pointer) signedIntType

/-- `_t'2 = lean_string_size(s1)` and `_t'3 = lean_string_size(s2)`. -/
def sizeCalls (pointer : Clight.CType) (ids : Identifiers) : List Clight.Statement :=
  [.call (some ids.firstSize) (.variable ids.size (StringSizeClight.sizeFunctionType pointer))
      [.variable ids.first pointer],
    .call (some ids.secondSize) (.variable ids.size (StringSizeClight.sizeFunctionType pointer))
      [.variable ids.second pointer]]

/-- The size comparison `_t'2 == _t'3`. -/
def sameSize (ids : Identifiers) : Clight.Expr :=
  .binary .equal (.tempVariable ids.firstSize uint64Type)
    (.tempVariable ids.secondSize uint64Type) signedIntType

/-- The `then` branch of the `&&`: `_t'4 = lean_string_eq_cold(s1, s2)`, then
`_t'1 = (_Bool) _t'4` and `_t'1 = (_Bool) _t'1`. -/
def coldStatement (pointer : Clight.CType) (ids : Identifiers) : Clight.Statement :=
  Clight.Statement.makeSeq [
    .call (some ids.coldTemporary)
      (.variable ids.cold (NatCompareClight.binaryType pointer boolType)) (arguments pointer ids),
    .setTemp ids.orTemporary (.cast (.tempVariable ids.coldTemporary boolType) boolType),
    .setTemp ids.orTemporary (.cast (.tempVariable ids.orTemporary signedIntType) boolType)]

/-- The `else` branch of the `||`: the size calls, then the `&&` on their results. -/
def slowStatement (pointer : Clight.CType) (ids : Identifiers) : Clight.Statement :=
  Clight.Statement.makeSeq (sizeCalls pointer ids ++ [
    .ifThenElse (sameSize ids) (coldStatement pointer ids)
      (Clight.Statement.makeSeq [.setTemp ids.orTemporary (.cast ScalarClight.zero boolType)])])

/-- `bool lean_string_eq(b_lean_obj_arg s1, b_lean_obj_arg s2)` before `SimplLocals`, with its
temporaries newest first, as in `fn_temps`. -/
def eqFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := boolType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := []
  temporaries := [(ids.coldTemporary, boolType), (ids.secondSize, uint64Type),
    (ids.firstSize, uint64Type), (ids.orTemporary, signedIntType)]
  body :=
    .sequence
      (Clight.Statement.makeSeq [
        .ifThenElse (sameObject pointer ids) (.setTemp ids.orTemporary ScalarClight.one)
          (slowStatement pointer ids)])
      (.return (some (.tempVariable ids.orTemporary signedIntType)))

/-- `uint8_t lean_string_dec_eq(b_lean_obj_arg s1, b_lean_obj_arg s2)` before `SimplLocals`:
the body calls `lean_string_eq(s1, s2)` into `_t'1` and returns it. -/
def decEqFunction (pointer : Clight.CType) (ids : Identifiers) : Clight.Function where
  returnType := uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.first, pointer), (ids.second, pointer)]
  variables := []
  temporaries := [(ids.decTemporary, boolType)]
  body :=
    .sequence
      (Clight.Statement.makeSeq [
        .call (some ids.decTemporary) (.variable ids.eq (NatCompareClight.binaryType pointer
          boolType)) (arguments pointer ids)])
      (.return (some (.tempVariable ids.decTemporary boolType)))

/-- The C symbol of `lean_string_dec_eq`. -/
def symbol : String := "lean_string_dec_eq"

end CertiLean.EmitC.StringEqClight
