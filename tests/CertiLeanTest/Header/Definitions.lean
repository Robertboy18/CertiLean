/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.NumberTrie
import CertiLean.Runtime.Header.Inline.UIntDefinitions
import CertiLean.ToClight.SelectionBytes
import CertiLean.Contract.Rows.Table
import CertiLeanTest.Header.Packs

/-!
# Tests for the table of the header functions on unboxed scalars

`UIntHeaderClight.definitions` against the header rows (`@[header_row]`): its symbols are distinct
and are the symbols of the integer and `Bool` rows (`lean_uintN_*`, `lean_usize_*`, `lean_intN_*`,
`lean_isize_*` and `lean_bool_*`) and of the 58 rows on floats (`Tactic.Header.Generate.floatRows`,
each checked against its header theorem `FloatRow.header`), together with the three conversions `lean_uint8_to_nat`, `lean_uint16_to_nat` and
`lean_uint32_to_nat` of `UIntHeaderClight.toNatDefinitions` and `lean_uint64_to_nat`
(`UIntHeaderClight.uint64ToNatDefinition`), which have no row (their result is a `lean_object *`;
their routes are `Clight1Literal.callsRefine_uintToNat` and
`Clight1Literal.callsRefine_uint64ToNat`), and, for every such row,
the theorem `∀ ident, function? symbol ident = some f` is added to the environment (so checked by
the kernel), where `f` is the function of the `Computes` statement of
the row with its identifiers (the parameters of type `Clight.Ident` of the theorem) the naming
`ident` at the C names of the entry (`UIntHeaderClight.Definition.names`), in order. Every row is
in the table, the fifteen comparisons of `Simulation.Rows.SignedCompare` (two temporaries `lhs` and
`rhs`) included; those of `ISize` have the bodies of those of `Int64`, as the 12 rows of `ISize`
as the 64-bit word (`Simulation.Rows.SignedWord`). The negative tests: the kernel rejects the same
theorem with the body of `lean_uint8_sub` for `lean_uint8_add`, with that of `lean_isize_sub` for
`lean_isize_add`, with that of `lean_int16_to_isize` for `lean_int8_to_isize`, with that of
`lean_int8_land` for `lean_int8_shift_right`, with that of `lean_int32_shift_left` for
`lean_int64_shift_left`, with that of `lean_uint64_shift_left` (no `sizeof`) for
`lean_usize_shift_left`, with that of `lean_int64_shift_right` for `lean_isize_shift_left`, with
that of `lean_int8_mod` for `lean_int8_div`, with that of
`lean_int32_div` (widened) for `lean_int64_div` (checked), with that of `lean_int32_abs` for
`lean_isize_abs`, with that of `lean_float_sub` for `lean_float_add` and with that of
`lean_float32_to_uint8` for `lean_float_to_uint8`.
-/

namespace CertiLeanTest.Header.Definitions

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header

example : UIntHeaderClight.symbols.length = 268 := by decide +kernel

/-- `lean_uint8_to_nat` and `lean_uint32_to_nat` have the body `toNat` at `.i8` and `.i32`
(`UIntHeaderClight.toNatFunction`), over every naming. -/
example (ident : String → Clight.Ident) :
    UIntHeaderClight.function? "lean_uint8_to_nat" ident =
        some (UIntHeaderClight.toNatFunction .i8 ident) ∧
      UIntHeaderClight.function? "lean_uint32_to_nat" ident =
        some (UIntHeaderClight.toNatFunction .i32 ident) :=
  ⟨rfl, rfl⟩

/-- `lean_uint64_to_nat` has the body `uint64ToNat` (`UIntHeaderClight.uint64ToNatFunction`), over
every naming. -/
example (ident : String → Clight.Ident) :
    UIntHeaderClight.function? "lean_uint64_to_nat" ident =
      some (UIntHeaderClight.uint64ToNatFunction ident) :=
  rfl

/-- `lean_isize_dec_lt` has the body of `lean_int64_dec_lt` (`ptrdiff_t` is `long` on LP64). -/
example : UIntHeaderClight.function? "lean_isize_dec_lt" =
    UIntHeaderClight.function? "lean_int64_dec_lt" := rfl

/-- A symbol that the table does not list has no body. -/
example (ident : String → Clight.Ident) : UIntHeaderClight.function? "lean_uint8_ad" ident = none := rfl

example : UIntHeaderClight.symbols.Nodup :=
  List.Pairwise.of_map (fun symbol => Utf8.number (Utf8.bytes symbol))
    (fun _ _ differ same => differ (same ▸ rfl))
    (of_decide_eq_true ((KeyTrie.nodupCheck_eq_decide _).symm.trans (by decide +kernel)))

/-- The statement `function? symbol ident = some f` for the function `f` of the
`Computes` statement of the theorem `computes`, whose parameters of type `Clight.Ident` are `ident`
at the C names of the entry of `symbol` (`UIntHeaderClight.Definition.names`), in order. -/
def bodyStatementAt (ident : Expr) (symbol : String) (computes : Name) : MetaM Expr := do
  let some definition := UIntHeaderClight.definitions.find? (·.symbol == symbol)
    | throwError "{symbol} is not in `UIntHeaderClight.definitions`"
  let info ← getConstInfo computes
  forallTelescope info.type fun xs body => do
    unless body.isAppOfArity ``Computes 5 do
      throwError "the statement of {computes} is not a `Computes` statement"
    let mut function := body.getArg! 2
    let mut names := definition.names
    for x in xs do
      if (← inferType x).isConstOf ``Clight.Ident then
        let name :: rest := names
          | throwError "{computes} has more identifiers than the C names of {symbol}"
        function := function.replaceFVar x (mkApp ident (toExpr name))
        names := rest
    unless names.isEmpty do
      throwError "{computes} has fewer identifiers than the C names of {symbol}"
    if function.hasAnyFVar (fun fvarId => xs.any (·.fvarId! == fvarId)) then
      throwError "the function of {computes} depends on more than its identifiers"
    let lookup := mkAppN (mkConst ``UIntHeaderClight.function?) #[toExpr symbol, ident]
    mkEq lookup (← mkAppM ``Option.some #[function])

/-- `bodyStatementAt` for every naming `ident`. -/
def bodyStatement (symbol : String) (computes : Name) : MetaM Expr :=
  withNaming fun ident => do mkForallFVars #[ident] (← bodyStatementAt ident symbol computes)

/-- The theorem `name` of `bodyStatement symbol computes`, proved by `rfl`. -/
def bodyTheorem (name : Name) (symbol : String) (computes : Name) : MetaM Declaration := do
  let type ← bodyStatement symbol computes
  let value ← forallTelescope type fun xs equation => do
    let some (_, _, right) := equation.eq? | throwError "not an equation"
    mkLambdaFVars xs (← mkEqRefl right)
  return .thmDecl { name, levelParams := [], type, value }

/-- The integer and `Bool` header rows other than the `*_to_float` and `*_to_float32` rows. -/
def integerRows : MetaM (Array Row) :=
  return (← headerRows).filter fun row =>
    ["lean_uint", "lean_usize", "lean_int", "lean_isize", "lean_bool"].any
      (row.symbol.startsWith ·) && !row.symbol.endsWith "_to_float" &&
      !row.symbol.endsWith "_to_float32"

/--
info: 210 integer and Bool header rows and 58 rows on floats, each the body of its symbol in
`UIntHeaderClight.definitions`
-/
#guard_msgs (whitespace := lax) in
run_meta do
  let (rows, outside) := (← integerRows).partition (UIntHeaderClight.symbols.contains ·.symbol)
  let entries := rows.map (fun row => (row.computes, row.symbol, row.computes)) ++
    Generate.floatRows.toArray.map fun row => (row.rowName, row.symbol, row.header)
  for i in [0:entries.size:16] do
    withNaming fun ident => do
      addPack (`CertiLeanTest.Header.Definitions.pack |>.appendIndexAfter (i / 16 + 1)) #[ident] <|
        ← (entries.extract i (i + 16)).mapM fun (row, symbol, computes) =>
          return (`CertiLeanTest.Header.Definitions.body ++ row, ← bodyStatementAt ident symbol computes)
  for symbol in UIntHeaderClight.symbols do
    unless rows.any (·.symbol == symbol) || Generate.floatRows.any (·.symbol == symbol) ||
        UIntHeaderClight.toNatDefinitions.any (·.symbol == symbol) ||
        symbol == UIntHeaderClight.uint64ToNatDefinition.symbol do
      throwError "{symbol} has no header row"
  IO.println s!"{rows.size} integer and Bool header rows and {Generate.floatRows.length} rows on \
    floats, each the body of its symbol in `UIntHeaderClight.definitions`"
  unless outside.isEmpty do
    throwError "integer header rows not in the table: {outside.map (·.symbol)}"

/-- info: rejected -/
#guard_msgs in
run_meta do
  let declaration ← bodyTheorem `CertiLeanTest.Header.Definitions.wrongBody "lean_uint8_add"
    ``CertiLean.Tactic.Header.UInt8.computes_sub
  match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
  | .ok _ => IO.println "accepted"
  | .error _ => IO.println "rejected"

-- The same at `ISize` as the 64-bit word: the body of `lean_isize_sub` for `lean_isize_add`, and
-- that of the conversion of `Int16` for `lean_int8_to_isize`.
/-- info: rejected
rejected -/
#guard_msgs in
run_meta do
  for (symbol, computes) in [("lean_isize_add", ``CertiLean.Tactic.Header.ISize.computes_sub),
      ("lean_int8_to_isize", ``CertiLean.Tactic.Header.Int16.computes_toISize)] do
    let declaration ← bodyTheorem `CertiLeanTest.Header.Definitions.wrongBody symbol computes
    match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
    | .ok _ => IO.println "accepted"
    | .error _ => IO.println "rejected"

-- The same at the floats: another operation, and the same operation at the other format.
/-- info: rejected
rejected -/
#guard_msgs in
run_meta do
  for (symbol, computes) in [("lean_float_add", ``CertiLean.Tactic.Header.Float.computes_sub),
      ("lean_float_to_uint8", ``CertiLean.Tactic.Header.Float32.computes_toUInt8_bits)] do
    let declaration ← bodyTheorem `CertiLeanTest.Header.Definitions.wrongBody symbol computes
    match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
    | .ok _ => IO.println "accepted"
    | .error _ => IO.println "rejected"

-- The same at the shifts: the body of `lean_int8_land` for `lean_int8_shift_right` (the same
-- names), and that of `lean_int32_shift_left` for `lean_int64_shift_left`.
/-- info: rejected
rejected -/
#guard_msgs in
run_meta do
  for (symbol, computes) in
      [("lean_int8_shift_right", ``CertiLean.Tactic.Header.Int8.computes_land),
        ("lean_int64_shift_left", ``CertiLean.Tactic.Header.Int32.computes_shiftLeft)] do
    let declaration ← bodyTheorem `CertiLeanTest.Header.Definitions.wrongBody symbol computes
    match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
    | .ok _ => IO.println "accepted"
    | .error _ => IO.println "rejected"

-- The same at the shifts of `size_t` and `ptrdiff_t`: the body of `lean_uint64_shift_left` (the
-- amount `b % 64`) for `lean_usize_shift_left` (`b % (sizeof(size_t) * 8)`), and that of
-- `lean_int64_shift_right` for `lean_isize_shift_left`.
/-- info: rejected
rejected -/
#guard_msgs in
run_meta do
  for (symbol, computes) in
      [("lean_usize_shift_left", ``CertiLean.Tactic.Header.UInt64.computes_shiftLeft),
        ("lean_isize_shift_left", ``CertiLean.Tactic.Header.Int64.computes_shiftRight)] do
    let declaration ← bodyTheorem `CertiLeanTest.Header.Definitions.wrongBody symbol computes
    match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
    | .ok _ => IO.println "accepted"
    | .error _ => IO.println "rejected"

-- The same at `abs`, `div` and `mod`: the body of `lean_int8_mod` for `lean_int8_div` (the same
-- names), that of `lean_int16_div` (widened to `int`) for `lean_int32_div` (widened to `long`), and
-- that of `lean_int32_abs` for `lean_isize_abs`.
/-- info: rejected
rejected
rejected -/
#guard_msgs in
run_meta do
  for (symbol, computes) in
      [("lean_int8_div", ``CertiLean.Tactic.Header.Int8.computes_mod),
        ("lean_int32_div", ``CertiLean.Tactic.Header.Int16.computes_div),
        ("lean_isize_abs", ``CertiLean.Tactic.Header.Int32.computes_abs)] do
    let declaration ← bodyTheorem `CertiLeanTest.Header.Definitions.wrongBody symbol computes
    match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
    | .ok _ => IO.println "accepted"
    | .error _ => IO.println "rejected"

-- A checked body (`lean_int64_div`) has one C name more than a widened one (the temporary of the
-- `long` quotient), so the theorem of `lean_int32_div` does not even give it a statement.
/--
error: CertiLean.Tactic.Header.Int32.computes_div has fewer identifiers than the C names of
lean_int64_div
-/
#guard_msgs (whitespace := lax) in
run_meta discard <| bodyStatement "lean_int64_div" ``CertiLean.Tactic.Header.Int32.computes_div

/--
info: 'CertiLeanTest.Header.Definitions.body.CertiLean.Tactic.Header.UInt32.computes_add'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiLeanTest.Header.Definitions.body.CertiLean.Tactic.Header.UInt32.computes_add

end CertiLeanTest.Header.Definitions
