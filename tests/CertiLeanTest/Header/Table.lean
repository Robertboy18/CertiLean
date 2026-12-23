/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Declaration

/-!
# Tests for the table of header theorems

`headerTheorem?` maps an extern function and its C function to the theorem about the `lean.h` body,
and `kindRejection` names that theorem in its rejection of the extern function. The negative tests:
a C function of another width or of another operation is not matched, `Float.add` (whose results a
relation represents) has no row, an extern function with no header theorem keeps the plain
rejection, `@[header_row]` rejects a theorem that is not a `Computes` statement about its function
and a vacuous one (unsatisfiable hypotheses, a hypothesis about an argument, a platform premise
other than `System.Platform.numBits = 64`, or a binder of a type it gives no argument: `Empty`,
`Fin 0`, the instance `Inhabited Empty`), and, over every extern function of the `UInt8`, `UInt16`,
`UInt32`, `UInt64`, `USize`, `Int8`, `Int16`, `Int32`, `Int64`, `ISize`, `Bool`, `Float` and
`Float32` namespaces, a row names a declaration of the namespace of its function whose statement mentions the
function, no function is matched with the C function of another one, and `kindRejection` names the
theorem of each function with a row and gives the plain rejection of each other one. Rows of
`USize` and `ISize`, and `UInt64.toUSize`, assume `System.Platform.numBits = 64`: rows for 64-bit
targets only.
`lean_box` has no row (an open goal): no Lean function has the C function `lean_box`, which the
generated C calls for the IR instruction `box`, so its theorem `Bool.computes_box` is not a row.
-/

open Lean CertiLean.Tactic.Header CertiLean.Tactic.Certify

/-- Fails unless `headerTheorem? f symbol` is `expected`. -/
def expectRow (f : Name) (symbol : String) (expected : Option Name) : CoreM Unit := do
  let row ← headerTheorem? f symbol
  unless row == expected do
    throwError "headerTheorem? {f} {symbol} is {row}, not {expected}"

run_meta expectRow `UInt32.add "lean_uint32_add" (some ``UInt32.computes_add)
run_meta expectRow `UInt64.toUInt32 "lean_uint64_to_uint32" (some ``UInt64.computes_toUInt32)
run_meta expectRow `UInt8.decLt "lean_uint8_dec_lt" (some ``UInt8.computes_decLt)
run_meta expectRow `UInt16.toUSize "lean_uint16_to_usize" (some ``UInt16.computes_toUSize)
run_meta expectRow `USize.div "lean_usize_div" (some ``USize.computes_div)
run_meta expectRow `Bool.toUInt64 "lean_bool_to_uint64" (some ``Bool.computes_toUInt64)
run_meta expectRow `Bool.toUInt8 "lean_bool_to_uint8" (some ``Bool.computes_toUInt8)
run_meta expectRow `Bool.toISize "lean_bool_to_isize" (some ``Bool.computes_toISize)
run_meta expectRow `Int8.add "lean_int8_add" (some ``Int8.computes_add)
run_meta expectRow `Int64.neg "lean_int64_neg" (some ``Int64.computes_neg)
run_meta expectRow `Int8.toInt16 "lean_int8_to_int16" (some ``Int8.computes_toInt16)
run_meta expectRow `Int64.toInt32 "lean_int64_to_int32" (some ``Int64.computes_toInt32)
run_meta expectRow `Int8.toFloat "lean_int8_to_float" (some ``Int8.computes_toFloat)
run_meta expectRow `UInt32.toFloat "lean_uint32_to_float" (some ``UInt32.computes_toFloat)
run_meta expectRow `USize.toFloat "lean_usize_to_float" (some ``USize.computes_toFloat)
run_meta expectRow `UInt8.toFloat32 "lean_uint8_to_float32" (some ``UInt8.computes_toFloat32)
run_meta expectRow `USize.toFloat32 "lean_usize_to_float32" (some ``USize.computes_toFloat32)
run_meta expectRow `Int64.toFloat32 "lean_int64_to_float32" (some ``Int64.computes_toFloat32)
-- The conversions of `ISize` to `double` and to `float` have the bodies of `Int64` on the
-- `size_t` word and assume `System.Platform.numBits = 64`.
run_meta expectRow `ISize.toFloat "lean_isize_to_float" (some ``ISize.computes_toFloat)
run_meta expectRow `ISize.toFloat32 "lean_isize_to_float32" (some ``ISize.computes_toFloat32)
run_meta expectRow `ISize.toFloat "lean_int64_to_float" (none)
run_meta expectRow `ISize.toFloat32 "lean_isize_to_float" (none)
run_meta expectRow `Float.beq "lean_float_beq" (some ``Float.computes_beq_toBits)
-- `Float.lt` and `Float.decLt` share the C function `lean_float_decLt`.
run_meta expectRow `Float.lt "lean_float_decLt" (some ``Float.computes_lt_toBits)
run_meta expectRow `Float.decLt "lean_float_decLt" (some ``Float.computes_decLt_toBits)
run_meta expectRow `Float.toUInt8 "lean_float_to_uint8" (some ``Float.computes_toUInt8)
run_meta expectRow `Float.toUInt64 "lean_float_to_uint64" (some ``Float.computes_toUInt64)
run_meta expectRow `Float.toUSize "lean_float_to_usize" (none)
run_meta expectRow `Float.toUInt16 "lean_float_to_uint32" (none)
run_meta expectRow `Float32.toUInt8 "lean_float32_to_uint8" (some ``Float32.computes_toUInt8)
run_meta expectRow `Float32.toInt32 "lean_float32_to_int32" (some ``Float32.computes_toInt32)
run_meta expectRow `Float32.toUSize "lean_float32_to_usize" (none)
run_meta expectRow `Float32.toUInt8 "lean_float_to_uint8" (none)
run_meta expectRow `Float.toInt8 "lean_float_to_int8" (some ``Float.computes_toInt8)
run_meta expectRow `Float.toInt64 "lean_float_to_int64" (some ``Float.computes_toInt64)
run_meta expectRow `Float.toISize "lean_float_to_isize" (none)
run_meta expectRow `Float.toInt16 "lean_float_to_int32" (none)
-- `lean_float_add` returns a `double` that reads as the sum, not one value per sum: not listed.
run_meta expectRow `Float.add "lean_float_add" (none)
-- `USize.computes_add`, `USize.computes_mul` and `UInt64.computes_toUSize` assume
-- `System.Platform.numBits = 64`: rows of 64-bit targets only.
run_meta expectRow `USize.add "lean_usize_add" (some ``USize.computes_add)
run_meta expectRow `USize.mul "lean_usize_mul" (some ``USize.computes_mul)
run_meta expectRow `USize.neg "lean_usize_neg" (some ``USize.computes_neg)
run_meta expectRow `UInt64.toUSize "lean_uint64_to_usize" (some ``UInt64.computes_toUSize)
-- The C function must be the one of the Lean function.
run_meta expectRow `UInt8.add "lean_uint32_add" (none)

/--
info: extern: implemented by the C function lean_uint64_div; the Clight body of its lean.h definition computes UInt64.div (CertiLean.Tactic.Header.UInt64.computes_div)
-/
#guard_msgs in
run_meta do
  IO.println ((← kindRejection `UInt64.div).getD "")

/--
info: extern: implemented by the C function lean_usize_mul; the Clight body of its lean.h definition computes USize.mul (CertiLean.Tactic.Header.USize.computes_mul)
-/
#guard_msgs in
run_meta do
  IO.println ((← kindRejection `USize.mul).getD "")

/--
info: extern: implemented by the C function lean_usize_add; the Clight body of its lean.h definition computes USize.add (CertiLean.Tactic.Header.USize.computes_add)
-/
#guard_msgs in
run_meta do
  IO.println ((← kindRejection `USize.add).getD "")

/--
info: extern: implemented by the C function lean_uint64_to_usize; the Clight body of its lean.h definition computes UInt64.toUSize (CertiLean.Tactic.Header.UInt64.computes_toUSize)
-/
#guard_msgs in
run_meta do
  IO.println ((← kindRejection `UInt64.toUSize).getD "")

-- A C function of another width is not matched.
run_meta expectRow `UInt32.add "lean_uint64_add" (none)
run_meta expectRow `UInt64.add "lean_uint32_add" (none)
run_meta expectRow `UInt16.add "lean_uint8_add" (none)
run_meta expectRow `USize.div "lean_uint64_div" (none)
run_meta expectRow `UInt64.div "lean_usize_div" (none)
run_meta expectRow `UInt8.toUInt16 "lean_bool_to_uint16" (none)
run_meta expectRow `Bool.toUInt16 "lean_uint8_to_uint16" (none)
-- A signed function is not matched with the unsigned C function of its bits.
run_meta expectRow `Int8.add "lean_uint8_add" (none)
run_meta expectRow `UInt32.mul "lean_int32_mul" (none)
-- Nor is the C function of another operation of the same width.
run_meta expectRow `UInt32.sub "lean_uint32_add" (none)
run_meta expectRow `UInt64.shiftLeft "lean_uint64_shift_right" (none)
run_meta expectRow `Float.lt "lean_float_decLe" (none)
run_meta expectRow `UInt32.toFloat "lean_uint64_to_float" (none)
-- `mixHash` has a contract in the number table (`Runtime.Contract.MixHash`) and no header row.
run_meta expectRow `mixHash "lean_uint64_mix_hash" (none)
-- The `lean.h` bodies with no theorem are not matched.
run_meta expectRow `UInt8.toFloat32 "lean_uint8_to_float" (none)
-- `log2`, the loop `uintN_t res = 0; while (a >= 2) { res++; a /= 2; }` of `lean.h`, has its rows
-- (`UIntType.computes_log2`, `Tactic.Header.Log2`); the row of `USize` assumes
-- `System.Platform.numBits = 64`.
run_meta expectRow `UInt8.log2 "lean_uint8_log2" (some ``UInt8.computes_log2)
run_meta expectRow `UInt16.log2 "lean_uint16_log2" (some ``UInt16.computes_log2)
run_meta expectRow `UInt32.log2 "lean_uint32_log2" (some ``UInt32.computes_log2)
run_meta expectRow `UInt64.log2 "lean_uint64_log2" (some ``UInt64.computes_log2)
run_meta expectRow `USize.log2 "lean_usize_log2" (some ``USize.computes_log2)
run_meta expectRow `UInt32.log2 "lean_uint64_log2" (none)
-- The shifts of `USize` and `ISize`, whose bodies take `sizeof(T) * 8`, have their theorems
-- (`Tactic.Header.USize`, `Tactic.Header.SizeShift`).
run_meta expectRow `USize.shiftLeft "lean_usize_shift_left" (some ``USize.computes_shiftLeft)
run_meta expectRow `USize.shiftRight "lean_usize_shift_right" (some ``USize.computes_shiftRight)
run_meta expectRow `ISize.shiftLeft "lean_isize_shift_left" (some ``ISize.computes_shiftLeft)
run_meta expectRow `ISize.shiftRight "lean_isize_shift_right" (some ``ISize.computes_shiftRight)
-- `ISize.add` has the body of `Int64.add` on the `size_t` word, and its own theorem.
run_meta expectRow `ISize.add "lean_isize_add" (some ``ISize.computes_add)
run_meta expectRow `ISize.add "lean_int64_add" (none)
-- `Int8.div` has its theorem (`Tactic.Header.SignedArithmetic`).
run_meta expectRow `Int8.div "lean_int8_div" (some ``Int8.computes_div)

-- An extern function with no header theorem keeps the plain rejection, and one with a theorem
-- names it: every extern function of the thirteen namespaces, both kinds occurring.
run_meta do
  let env ← getEnv
  let roots : List Name :=
    [`UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize, `Bool,
      `Float, `Float32]
  let externs : Array (Name × String) := env.constants.fold (init := #[]) fun acc f _ =>
    if roots.contains f.getRoot then
      match getExternNameFor env `c f with
      | some symbol => acc.push (f, symbol)
      | none => acc
    else acc
  let mut plain : Nat := 0
  let mut named : Nat := 0
  for (f, symbol) in externs do
    let rejection := s!"extern: implemented by the C function {symbol}"
    let row ← headerTheorem? f symbol
    let expected := match row with
      | some t => s!"{rejection}; the Clight body of its lean.h definition computes {f} ({t})"
      | none => rejection
    unless (← kindRejection f) == some expected do
      throwError "the rejection of {f} is not {expected}"
    if row.isSome then named := named + 1 else plain := plain + 1
  unless plain > 0 && named > 0 do
    throwError "{plain} plain rejections and {named} naming a theorem"

/-- info: extern: implemented by the C function lean_nat_add -/
#guard_msgs in
run_meta do
  IO.println ((← kindRejection `Nat.add).getD "")

-- Every extern function of the thirteen namespaces, and the 74 of `Init.Data.UInt.Basic`.
/--
info: 395 extern functions, 256 with a header theorem
Init.Data.UInt.Basic: 74 extern functions, 73 with a header theorem
-/
#guard_msgs in
run_meta do
  let env ← getEnv
  let roots : List Name :=
    [`UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize, `Bool,
      `Float, `Float32]
  let externs : Array (Name × String) := env.constants.fold (init := #[]) fun acc f _ =>
    if roots.contains f.getRoot then
      match getExternNameFor env `c f with
      | some symbol => acc.push (f, symbol)
      | none => acc
    else acc
  let mut rows := 0
  for (f, symbol) in externs do
    if let some t ← headerTheorem? f symbol then
      rows := rows + 1
      let some info := env.find? t | throwError "{t} is not a declaration"
      unless t.getPrefix == `CertiLean.Tactic.Header ++ f.getRoot do
        throwError "{t}, the theorem of {f}, is not in the namespace of {f.getRoot}"
      unless info.type.getUsedConstants.contains f do
        throwError "the statement of {t} does not mention {f}"
    for (g, other) in externs do
      if other != symbol && (← headerTheorem? f other).isSome then
        throwError "{f} is matched with {other}, the C function of {g}"
  IO.println s!"{externs.size} extern functions, {rows} with a header theorem"
  let some module := env.getModuleIdx? `Init.Data.UInt.Basic
    | throwError "no module Init.Data.UInt.Basic"
  let basic := env.header.moduleData[module.toNat]!.constNames.filterMap fun f =>
    (getExternNameFor env `c f).map (f, ·)
  let covered ← basic.filterM fun (f, symbol) => return (← headerTheorem? f symbol).isSome
  IO.println s!"Init.Data.UInt.Basic: {basic.size} extern functions, {covered.size} with a \
    header theorem"

-- The attribute rejects a theorem whose statement does not mention the function, and one that is
-- not a `Computes` statement.
/-- error: the statement of notAboutAdd does not mention UInt32.add -/
#guard_msgs in
@[header_row UInt32.add "lean_uint32_add"]
theorem notAboutAdd (a : UInt32) : a = a := rfl

/-- error: the statement of notComputes is not a `Computes` statement -/
#guard_msgs in
@[header_row UInt32.add "lean_uint32_add"]
theorem notComputes (a b : UInt32) : UInt32.add a b = a + b := rfl

-- The attribute rejects a vacuous theorem: its hypotheses `first = second` and `first ≠ second`
-- hold at no identifiers.
/--
error: the hypothesis first = second of vacuousAdd is not decided true at the distinct identifiers 1, 2, …, so the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Runtime.Header.Inline in
@[header_row UInt32.add "lean_uint32_add"]
theorem vacuousAdd {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident} (same : first = second) (distinct : first ≠ second)
    (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (UInt32.add a b)) :=
  absurd same distinct

-- And one with a hypothesis about an argument, which it does not decide.
/--
error: the hypothesis a = 0 of zeroAdd mentions a binder that is not an identifier, so `header_row` cannot check that it holds
-/
#guard_msgs (whitespace := lax) in
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Runtime.Header.Inline in
@[header_row UInt32.add "lean_uint32_add"]
theorem zeroAdd {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident} (distinct : first ≠ second) (a b : UInt32) (_ : a = 0) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (UInt32.add a b)) :=
  UInt32.computes_add distinct a b

-- And one with a binder of an empty type, which no argument inhabits: `Empty`, `Fin 0`, and an
-- instance of the empty class `Inhabited Empty`.
/--
error: the binder impossible : Empty of emptyAdd is not of type `Clight.Ident`, an integer type, `Float`, `Float32`, `Bool`, `Concrete.CheckedProgram` or `Concrete.Runtime.Interface`, so `header_row` gives it no argument and the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Runtime.Header.Inline in
@[header_row UInt32.add "lean_uint32_add"]
theorem emptyAdd {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident} (distinct : first ≠ second) (impossible : Empty) (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (UInt32.add a b)) :=
  nomatch impossible

/--
error: the binder index : Fin 0 of finZeroAdd is not of type `Clight.Ident`, an integer type, `Float`, `Float32`, `Bool`, `Concrete.CheckedProgram` or `Concrete.Runtime.Interface`, so `header_row` gives it no argument and the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Runtime.Header.Inline in
@[header_row UInt32.add "lean_uint32_add"]
theorem finZeroAdd {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident} (distinct : first ≠ second) (index : Fin 0) (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (UInt32.add a b)) :=
  index.elim0

/--
error: the binder inst : Inhabited Empty of emptyInstanceAdd is not of type `Clight.Ident`, an integer type, `Float`, `Float32`, `Bool`, `Concrete.CheckedProgram` or `Concrete.Runtime.Interface`, so `header_row` gives it no argument and the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Runtime.Header.Inline in
@[header_row UInt32.add "lean_uint32_add"]
theorem emptyInstanceAdd {program : Concrete.CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {first second : Clight.Ident} [Inhabited Empty]
    (distinct : first ≠ second) (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (UInt32.add a b)) :=
  (default : Empty).elim

-- And one whose platform premise is not `System.Platform.numBits = 64`, the one hypothesis it takes
-- as stated: it does not decide `System.Platform.numBits = 32`.
/--
error: the hypothesis System.Platform.numBits = 32 of size32Add is not decided true at the distinct identifiers 1, 2, …, so the row may be vacuous
-/
#guard_msgs (whitespace := lax) in
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Runtime.Header.Inline in
@[header_row UInt32.add "lean_uint32_add"]
theorem size32Add {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {first second : Clight.Ident} (_ : System.Platform.numBits = 32) (distinct : first ≠ second)
    (a b : UInt32) :
    Computes program runtime (UIntHeaderClight.add .uint32 first second) [.int a, .int b]
      (.int (UInt32.add a b)) :=
  UInt32.computes_add distinct a b

-- None is registered.
run_meta do
  for row in ← headerRows do
    if [`notAboutAdd, `notComputes, `vacuousAdd, `zeroAdd, `emptyAdd,
        `finZeroAdd, `emptyInstanceAdd, `size32Add].contains row.computes then
      throwError "{row.computes} is registered"

-- `lean_box` has no row: `Bool.computes_box` is about its body, but no Lean function has the C
-- function `lean_box`.
run_meta do
  if (← headerRows).any (·.symbol == "lean_box") then
    throwError "lean_box has a header row"
