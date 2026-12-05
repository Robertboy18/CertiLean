/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Table
import LeanCodegen.Tactic.Header.Float
import LeanCodegen.Runtime.Header.Inline.UIntDefinitions
import LeanCodegen.Runtime.Header.Inline.OfNatDefinitions
import LeanCodegen.CompCert.V318.Rocq

/-!
# The Clight bodies of the header theorems

For every header row (`Tactic.Header.Row`) and every other `Computes` theorem about a `lean.h`
function (`unregistered`), this file prints one line: the C function, the theorem, and the Clight
function of its statement rendered by `RocqEncoding.renderFunction`, with the identifier variables
of the statement numbered 1, 2, … in the order of their binders (the five
`lean_uintN_log2` are header rows, `UInt8.computes_log2`, …, `USize.computes_log2`, and their lines
are those of the rows). It also prints one line for each table body of a `lean.h` function that
has no `Computes` theorem (`tableOnly`: the bodies of
`lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat`, of `lean_uint8_of_nat`,
…, `lean_usize_of_nat`, of `lean_int8_of_nat`, …, `lean_isize_of_nat`, of `lean_int8_of_int`, …,
`lean_isize_of_int`, of `lean_scalar_to_int64` and of `lean_uint8_of_nat_mk`, …,
`lean_usize_of_nat_mk`): the C function, the
table function, the Clight function over the naming `naming` of the C names of the definition, and
these C names separated by commas. `check_header_models.py` compares each line with the `clightgen`
output of the `lean.h` definition of the C function.

For the self-test of `check_header_models.py` it also prints, for every theorem line, the line
`mutant`, the C function, the theorem and the Clight function of the statement of the theorem with
its function changed to `mutant` of it (a `return` after the body), extracted as the theorem's own
function is: `check_header_models.py --self-test` fails unless it finds every such function
different from clightgen's output, so a line whose function were not read from its theorem's
statement would fail it.

Run from the repository root, after `lake build LeanCodegen.Tactic.Header.Table
LeanCodegen.Tactic.Header.Float LeanCodegen.Runtime.Header.Inline.UIntDefinitions
LeanCodegen.Runtime.Header.Inline.OfNatDefinitions`:
`lake env lean audit/fixtures/HeaderModels.lean`.
-/

namespace LeanCodegen.Audit.HeaderModels

open Lean Meta
open LeanCodegen.CompCert.V318
open LeanCodegen.Tactic.Header

/-- The `Computes` theorems about `lean.h` functions that are not registered as header rows: the
`double` theorems, which are stated against the binary64 operations of the model. (The `size_t`
and `uint64_t` theorems that assume `System.Platform.numBits = 64` are header rows.) -/
def unregistered : List (Name × String) :=
  [(``Float.computes_add, "lean_float_add"), (``Float.computes_sub, "lean_float_sub"),
    (``Float.computes_mul, "lean_float_mul"), (``Float.computes_div, "lean_float_div"),
    (``Float.computes_negate, "lean_float_negate"), (``Float.computes_beq, "lean_float_beq"),
    (``Float.computes_decLe, "lean_float_decLe"), (``Float.computes_decLt, "lean_float_decLt"),
    (``Float.computes_ofUInt8, "lean_uint8_to_float"),
    (``Float.computes_ofUInt16, "lean_uint16_to_float"),
    (``Float.computes_ofUInt32, "lean_uint32_to_float"),
    (``Float.computes_ofUInt64, "lean_uint64_to_float"),
    (``Float.computes_ofUSize, "lean_usize_to_float"),
    (``Float.computes_toFloat32, "lean_float_to_float32"),
    (``Float.computes_ofFloat32, "lean_float32_to_float")]

/-- The table bodies of `lean.h` functions that have no `Computes` theorem: `lean_uint8_to_nat`,
`lean_uint16_to_nat` and `lean_uint32_to_nat` (`UIntHeaderClight.toNatDefinitions`, the body
`UIntHeaderClight.toNatFunction`), which have no header row since their result is a
`lean_object *`, and `lean_uint8_of_nat`, …, `lean_usize_of_nat` (`OfNatClight.definitions`, the
body `OfNatClight.clight1OfNatFunction`) and `lean_int8_of_nat`, …, `lean_isize_of_nat`
(`OfNatClight.intDefinitions`, the body `OfNatClight.clight1IntOfNatFunction`),
`lean_int8_of_int`, …, `lean_isize_of_int` (`OfNatClight.ofIntDefinitions`, the same body at the
inner call `OfNatClight.ofIntInner`), `lean_scalar_to_int64`
(`OfNatClight.scalarToInt64Definition`, the body `NatCompareClight.clight1ScalarToIntFunction`)
and `lean_uint8_of_nat_mk`, …, `lean_usize_of_nat_mk` (`OfNatClight.ofBitVecDefinitions`, the
body `OfNatClight.clight1OfNatMkFunction`), which have no header row since their argument is a
`lean_object *`. -/
def tableOnly : List (Name × EmitC.UIntHeaderClight.Definition) :=
  EmitC.UIntHeaderClight.toNatDefinitions.map (``EmitC.UIntHeaderClight.toNatFunction, ·) ++
    EmitC.OfNatClight.definitions.map (``EmitC.OfNatClight.clight1OfNatFunction, ·) ++
    EmitC.OfNatClight.intDefinitions.map (``EmitC.OfNatClight.clight1IntOfNatFunction, ·) ++
    EmitC.OfNatClight.ofIntDefinitions.map (``EmitC.OfNatClight.clight1IntOfNatFunction, ·) ++
    [(``EmitC.NatCompareClight.clight1ScalarToIntFunction,
      EmitC.OfNatClight.scalarToInt64Definition)] ++
    EmitC.OfNatClight.ofBitVecDefinitions.map (``EmitC.OfNatClight.clight1OfNatMkFunction, ·)

/-- The naming of the C names `names` of a table definition that numbers them 1, 2, … in the
order of `names`. -/
def naming (names : List String) (name : String) : Clight.Ident :=
  FrontendHelpers.positiveAdvance .one (names.idxOf name)

/-- The expression of the positive identifier `n` (`Clight.Positive.one` when `n ≤ 1`). -/
def positive (n : Nat) : Expr :=
  if n ≤ 1 then mkConst ``Clight.Positive.one
  else
    mkApp (mkConst (if n % 2 = 0 then ``Clight.Positive.bit0 else ``Clight.Positive.bit1))
      (positive (n / 2))
termination_by n
decreasing_by omega

/-- The function `f` with a `return` without a value after its body: the function of the theorem
whose function is changed to `mutant f`, which `check_header_models.py --self-test` must find
different from clightgen's output. -/
def mutant (f : Clight.Function) : Clight.Function :=
  { f with body := .sequence f.body (.return none) }

/-- The Clight function of the statement of the `Computes` theorem `name`, rendered by
`RocqEncoding.renderFunction`: with its identifier variables numbered 1, 2, … in the order of
their binders, and, when `mutated`, the function of the statement changed to `mutant` of it. -/
unsafe def renderBody (name : Name) (mutated : Bool := false) : MetaM String := do
  forallTelescope (← getConstInfo name).type fun xs body => do
    unless body.isAppOfArity ``Runtime.Header.Inline.Computes 5 do
      throwError "{name} is not a `Computes` statement"
    let function := body.getArg! 2
    let function := if mutated then mkApp (mkConst ``mutant) function else function
    let mut idents := #[]
    for x in xs do
      if (← inferType x).isConstOf ``Clight.Ident && function.containsFVar x.fvarId! then
        idents := idents.push x
    let function := function.replaceFVars idents
      ((Array.range idents.size).map fun i => positive (i + 1))
    if function.hasFVar then
      throwError "the function of {name} depends on a variable that is not an identifier"
    evalExpr String (mkConst ``String)
      (mkApp (mkConst ``RocqEncoding.renderFunction) function)

#eval show MetaM Unit from do
  let rows := (← headerRows).toList.map fun row => (row.computes, row.symbol)
  let theorems := rows ++ unregistered
  for (name, symbol) in theorems do
    IO.println s!"{symbol}\t{name}\t{← renderBody name}"
  for (name, definition) in tableOnly do
    let function := definition.function (naming definition.names)
    IO.println (s!"{definition.symbol}\t{name}\t{RocqEncoding.renderFunction function}\t" ++
      ",".intercalate definition.names)
  for (name, symbol) in theorems do
    IO.println s!"mutant\t{symbol}\t{name}\t{← renderBody name (mutated := true)}"

end LeanCodegen.Audit.HeaderModels
