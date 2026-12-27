/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Runtime.Header.Inline.DivExactDefinitions
public meta import CertiLean.Runtime.Header.Inline.Int64SintDefinitions
public meta import CertiLean.Runtime.Header.Inline.IntDivDefinitions
public meta import CertiLean.Runtime.Header.Inline.Nat.AbsDefinitions
public meta import CertiLean.Runtime.Header.Inline.Nat.ArithDefinitions
public meta import CertiLean.Runtime.Header.Inline.Nat.CompareDefinitions
public meta import CertiLean.Runtime.Header.Inline.OfNatDefinitions
public meta import CertiLean.Runtime.Header.Inline.UIntDefinitions

public import CertiLean.Base.Utf8Of
public import CertiLean.Runtime.Header.Inline.DivExactDefinitions
public import CertiLean.Runtime.Header.Inline.Int64SintDefinitions
public import CertiLean.Runtime.Header.Inline.IntDivDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.AbsDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.ArithDefinitions

/-!
# The pre-encoded keys of the header selections of the lowering

`lowerTranslationUnit` (`CertiLean/ToClight/Function.lean`) adds to the definitions of a unit the
bodies of the `lean.h` functions that the unit declares and does not define: the entries of
`EmitC.UIntHeaderClight.definitions` (`headerBodies`), the comparisons of
`EmitC.NatCompareClight.comparisons` (`natCompareBodies`), the kinds of `EmitC.OfNatClight.Kind.all`
by their `ofBitVec`, conversion, signed conversion and `Int` conversion symbols (`ofBitVecBodies`,
`ofNatBodies`, `intOfNatBodies`, `ofIntBodies`), the kinds of `EmitC.IntArithClight.Kind.all`
(`intArithBodies`) and of `EmitC.NatArithClight.Kind.all` (`natArithBodies`), `lean_nat_abs`
(`natAbsSelected`) with the names of `EmitC.NatAbsClight.calleeNames`, by which the selections of
`natCompareBodies` and `intArithBodies` also take the functions that `lean_nat_abs` calls
(`selectionDeclarationBytes`), the kinds of `EmitC.DivExactClight.Kind.all` (`divExactBodies`), and
`lean_nat_to_int`, `lean_scalar_to_int64` and `lean_int64_to_int` (`natToIntBody`,
`scalarToInt64Bodies`, `intArithFlags`). The selections compare the UTF-8 bytes of the names of the
unit (`Utf8.bytes`) with the bytes of these keys, which this module gives as list literals that the
elaborator computes (`utf8_bytes_of%` for a table, `utf8_bytes%` for one name), so that a kernel
evaluation of the lowering encodes no key and compares no two strings. Each key list but the three
of the `Int` functions and the one of the `Nat` arithmetic has its link with the bytes of the keys
(`_eq`, by `decide +kernel`), from which the selections' `_eq` theorems restate them as filters by
the strings; `intArithSymbolBytes`, `toIntSymbolBytes`, `int64ToIntNameBytes` and
`natArithSymbolBytes`, which no theorem restates by the strings, are checked against the bytes of
their keys by `#guard` in `CertiLeanTest.EmitC`.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

/-- The UTF-8 bytes of the symbols of `EmitC.UIntHeaderClight.definitions`, in table order, which the elaborator
computes (`utf8_bytes_of%`): `headerBodies` compares them with the bytes of the names of `items`, so that the symbols
of the table are not encoded when it is evaluated. -/
def headerSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.UIntHeaderClight.definitions.map (·.symbol))

/-- `headerSymbolBytes` is the bytes of the symbols of `EmitC.UIntHeaderClight.definitions`. -/
theorem headerSymbolBytes_eq :
    headerSymbolBytes = EmitC.UIntHeaderClight.definitions.map fun definition => Utf8.bytes definition.symbol := by
  decide +kernel

end CertiLean.EmitC.ToClight

namespace CertiLean.EmitC.UIntHeaderClight

open CertiLean.CompCert.V318

/-- The Clight1 body of the function `symbol` of `definitions` over the naming `ident`, or `none` when
`definitions` does not list `symbol`. It compares bytes with `ToClight.headerSymbolBytes`, so a kernel
evaluation encodes only `symbol`. -/
def function? (symbol : String) (ident : String → Clight.Ident) : Option Clight.Function :=
  ((ToClight.headerSymbolBytes.zip definitions).find? fun entry =>
    Utf8.equalBytes entry.1 (Utf8.bytes symbol)).map fun entry => entry.2.function ident

/-- `function?` takes the first entry of `definitions` with the symbol `symbol`. -/
theorem function?_eq (symbol : String) (ident : String → Clight.Ident) :
    function? symbol ident =
      (definitions.find? (·.symbol == symbol)).map fun definition => definition.function ident := by
  have lookup (table : List Definition) :
      ((table.map fun entry => Utf8.bytes entry.symbol).zip table).find?
          (fun entry => Utf8.equalBytes entry.1 (Utf8.bytes symbol)) =
        (table.find? (·.symbol == symbol)).map fun entry => (Utf8.bytes entry.symbol, entry) := by
    induction table with
    | nil => rfl
    | cons head tail ih =>
      have same : Utf8.equalBytes (Utf8.bytes head.symbol) (Utf8.bytes symbol) = (head.symbol == symbol) :=
        Bool.eq_iff_iff.mpr (Utf8.equalBytes_bytes_iff.trans beq_iff_eq.symm)
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons, same, ih]
      cases head.symbol == symbol <;> rfl
  rw [function?, ToClight.headerSymbolBytes_eq, lookup, Option.map_map]
  rfl

end CertiLean.EmitC.UIntHeaderClight

namespace CertiLean.EmitC.ToClight

/-- The UTF-8 bytes of the `dec` wrappers of `EmitC.NatCompareClight.comparisons`, in table order, which the
elaborator computes (`utf8_bytes_of%`), for `natCompareBodies`. -/
def natCompareDecBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.NatCompareClight.comparisons.map (·.dec))

/-- `natCompareDecBytes` is the bytes of the `dec` wrappers of `EmitC.NatCompareClight.comparisons`. -/
theorem natCompareDecBytes_eq :
    natCompareDecBytes = EmitC.NatCompareClight.comparisons.map fun comparison => Utf8.bytes comparison.dec := by
  decide +kernel

/-- The UTF-8 bytes of the `ofBitVec` symbols (`EmitC.OfNatClight.Kind.mkSymbol`) of `EmitC.OfNatClight.Kind.all`, in
table order, which the elaborator computes (`utf8_bytes_of%`), for `ofBitVecBodies`. -/
def ofBitVecSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.OfNatClight.Kind.all.map (·.mkSymbol))

/-- `ofBitVecSymbolBytes` is the bytes of the `ofBitVec` symbols of `EmitC.OfNatClight.Kind.all`. -/
theorem ofBitVecSymbolBytes_eq :
    ofBitVecSymbolBytes = EmitC.OfNatClight.Kind.all.map fun kind => Utf8.bytes kind.mkSymbol := by
  decide +kernel

/-- The UTF-8 bytes of the conversion symbols (`EmitC.OfNatClight.Kind.symbol`) of `EmitC.OfNatClight.Kind.all`, in
table order, which the elaborator computes (`utf8_bytes_of%`), for `ofNatBodies`. -/
def ofNatSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.OfNatClight.Kind.all.map (·.symbol))

/-- `ofNatSymbolBytes` is the bytes of the conversion symbols of `EmitC.OfNatClight.Kind.all`. -/
theorem ofNatSymbolBytes_eq :
    ofNatSymbolBytes = EmitC.OfNatClight.Kind.all.map fun kind => Utf8.bytes kind.symbol := by
  decide +kernel

/-- The UTF-8 bytes of the signed conversion symbols (`EmitC.OfNatClight.Kind.intSymbol`) of
`EmitC.OfNatClight.Kind.all`, in table order, which the elaborator computes (`utf8_bytes_of%`), for
`intOfNatBodies`. -/
def intOfNatSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.OfNatClight.Kind.all.map (·.intSymbol))

/-- `intOfNatSymbolBytes` is the bytes of the signed conversion symbols of `EmitC.OfNatClight.Kind.all`. -/
theorem intOfNatSymbolBytes_eq :
    intOfNatSymbolBytes = EmitC.OfNatClight.Kind.all.map fun kind => Utf8.bytes kind.intSymbol := by
  decide +kernel

/-- The UTF-8 bytes of the `Int` conversion symbols (`EmitC.OfNatClight.Kind.ofIntSymbol`) of
`EmitC.OfNatClight.Kind.all`, in table order, which the elaborator computes (`utf8_bytes_of%`), for `ofIntBodies`. -/
def ofIntSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.OfNatClight.Kind.all.map (·.ofIntSymbol))

/-- `ofIntSymbolBytes` is the bytes of the `Int` conversion symbols of `EmitC.OfNatClight.Kind.all`. -/
theorem ofIntSymbolBytes_eq :
    ofIntSymbolBytes = EmitC.OfNatClight.Kind.all.map fun kind => Utf8.bytes kind.ofIntSymbol := by
  decide +kernel

/-- The UTF-8 bytes of `EmitC.NatToIntClight.symbol` (`lean_nat_to_int`), a list literal that `utf8_bytes%`
computes from the string literal, for `natToIntBody`. -/
def natToIntSymbolBytes : List UInt8 := utf8_bytes% "lean_nat_to_int"

/-- `natToIntSymbolBytes` is the bytes of `EmitC.NatToIntClight.symbol`. -/
theorem natToIntSymbolBytes_eq : natToIntSymbolBytes = Utf8.bytes EmitC.NatToIntClight.symbol := by
  decide +kernel

/-- The UTF-8 bytes of `EmitC.NatCompareClight.scalarToInt64Name` (`lean_scalar_to_int64`), a list literal that
`utf8_bytes%` computes from the string literal, for `scalarToInt64Bodies`. -/
def scalarToInt64NameBytes : List UInt8 := utf8_bytes% "lean_scalar_to_int64"

/-- `scalarToInt64NameBytes` is the bytes of `EmitC.NatCompareClight.scalarToInt64Name`. -/
theorem scalarToInt64NameBytes_eq :
    scalarToInt64NameBytes = Utf8.bytes EmitC.NatCompareClight.scalarToInt64Name := by
  decide +kernel

/-- The UTF-8 bytes of the symbols of `EmitC.IntArithClight.Kind.all` (`lean_int_neg`, `lean_int_add`, `lean_int_sub`,
`lean_int_mul`, `lean_int_div`, `lean_int_ediv`, `lean_int_mod` and `lean_int_emod`), in table order, which the elaborator computes (`utf8_bytes_of%`), for `intArithBodies`. -/
def intArithSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.IntArithClight.Kind.all.map (·.symbol))

/-- The UTF-8 bytes of the symbols of `EmitC.IntArithClight.ToInt.all` (`lean_int8_to_int`, `lean_int16_to_int`,
`lean_int32_to_int`, `lean_int64_to_int_sint` and `lean_isize_to_int`), in table order, which the elaborator computes
(`utf8_bytes_of%`), for `toIntBodies`. -/
def toIntSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.IntArithClight.ToInt.all.map (·.symbol))

/-- The UTF-8 bytes of `EmitC.IntArithClight.int64ToIntName` (`lean_int64_to_int`), a list literal that `utf8_bytes%`
computes from the string literal, for `intArithFlags`. -/
def int64ToIntNameBytes : List UInt8 := utf8_bytes% "lean_int64_to_int"

/-- The UTF-8 bytes of the symbols of `EmitC.NatArithClight.Kind.all` (`lean_nat_add`,
`lean_nat_sub`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_mul`, `lean_nat_land`, `lean_nat_lor`,
`lean_nat_lxor` and `lean_nat_shiftr`), in table order, which the elaborator computes (`utf8_bytes_of%`), for
`natArithBodies`. -/
def natArithSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.NatArithClight.Kind.all.map (·.symbol))

/-- The UTF-8 bytes of `EmitC.NatAbsClight.symbol` (`lean_nat_abs`), a list literal that
`utf8_bytes%` computes from the string literal, for `natAbsSelected`. -/
def natAbsSymbolBytes : List UInt8 := utf8_bytes% "lean_nat_abs"

/-- `natAbsSymbolBytes` is the bytes of `EmitC.NatAbsClight.symbol`. -/
theorem natAbsSymbolBytes_eq : natAbsSymbolBytes = Utf8.bytes EmitC.NatAbsClight.symbol := by
  decide +kernel

/-- The UTF-8 bytes of `EmitC.NatAbsClight.calleeNames` (`lean_int_dec_lt` and `lean_int_neg`), in
order, which the elaborator computes (`utf8_bytes_of%`), for `selectionDeclarationBytes`. -/
def natAbsCalleeBytes : List (List UInt8) :=
  utf8_bytes_of% EmitC.NatAbsClight.calleeNames

/-- `natAbsCalleeBytes` is the bytes of `EmitC.NatAbsClight.calleeNames`. -/
theorem natAbsCalleeBytes_eq : natAbsCalleeBytes = EmitC.NatAbsClight.calleeNames.map Utf8.bytes := by
  decide +kernel

/-- The UTF-8 bytes of the symbols of `EmitC.DivExactClight.Kind.all` (`lean_nat_div_exact` and
`lean_int_div_exact`), in order, which the elaborator computes (`utf8_bytes_of%`), for
`divExactBodies`. -/
def divExactSymbolBytes : List (List UInt8) :=
  utf8_bytes_of% (EmitC.DivExactClight.Kind.all.map (·.symbol))

/-- `divExactSymbolBytes` is the bytes of the symbols of `EmitC.DivExactClight.Kind.all`. -/
theorem divExactSymbolBytes_eq :
    divExactSymbolBytes = EmitC.DivExactClight.Kind.all.map fun kind => Utf8.bytes kind.symbol := by
  decide +kernel

end CertiLean.EmitC.ToClight
