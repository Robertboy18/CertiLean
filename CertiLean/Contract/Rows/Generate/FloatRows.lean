/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Rows.Generate.Signed

/-!
# The rows of the `double` and `float` functions of `lean.h`, generated from one table

`floatRows` is the one table of the functions of `lean.h` on a C `double` (`Float`) and a C `float`
(`Float32`) whose body is one expression or one cast. For each of the two types
(`FloatType.all`), with the word of `lean.h` in its name (`lean_float_add`, `lean_float32_add`):

* the arithmetic `add`, `sub`, `mul`, `div` and `neg` (`FloatRow.arithmetic`, `FloatRow.neg`);
* the comparisons `beq`, `lt` and `le`, and the decisions `decLt` and `decLe`, whose C functions are
  those of `lt` and `le` (`FloatRow.comparison`);
* the conversions from `UInt8`, …, `USize` and `Int8`, …, `ISize` (`FloatRow.ofWord`,
  `FloatRow.ofSigned`) and the casts to `UInt8`, …, `UInt64` and `Int8`, …, `Int64`
  (`FloatRow.toWord`, `FloatRow.toSigned`);
* the conversion to the other type (`FloatRow.convert`).

The casts to `USize` and `ISize` are not in the table: their bodies call another function of
`lean.h` or test `sizeof(size_t)`.

A value of a row is its bits, a `UInt64` for a `double` and a `UInt32` for a `float`, and what the
kernel function of a row says about Lean is read through `Float.ofBits`, which sends every NaN
pattern to `Float.nan`:

* a comparison, a cast or a conversion from an integer is the Lean function on the floats that
  `Float.ofBits` reads from the bits, with a `Float` result given by its bits `Float.toBits`;
* the arithmetic is the operation of `CompCert.V318.Concrete.FloatFormat` on the bits, which also
  gives the sign and the payload of a NaN result; it reads as Lean's operation for all bits
  (`Binary64.ofBits_add`: `Float.ofBits (FloatFormat.add a b) = Float.ofBits a + Float.ofBits b`,
  and `ofBits_sub`, `ofBits_mul`, `ofBits_div`, `ofBits_neg`, and the same for `Binary32`);
* `Float.toFloat32` and `Float32.toFloat` are opaque in Lean, so their rows give the C conversion
  of the bits (`Binary64.toSingle`, `Binary64.ofSingle`) and say nothing about a Lean definition.

From the table, `float_source_rows` declares the source rows `Source.Rows.floatAdd` …,
`float_rows%` lists them, `float_definitions%` lists the entries of `UIntHeaderClight.definitions`,
one for each C function, and `FloatRow.body` and `FloatRow.header` give the Clight body and the
header theorem of a row, from which `Call.Rows` makes its table body.

`floatExports` is the table of the functions of the runtime library on one `double` or `float` that
Lean defines: `lean_float_to_bits`, the C function of `Float.toBits` and of the projection
`Float.toModel`; `lean_float_of_bits`, that of `Float.ofBits` and of the constructor `Float.ofModel`;
and the tests `lean_float_isnan`, `lean_float_isfinite` and `lean_float_isinf`; and the same for
`Float32`. `lean.h` only declares them, so they are no rows of `floatRows`: `float_export_source_rows`
declares their source rows `Source.Exports.floatToBits` …, `float_export_ops` the type `ScalarOp` of
these operations, and their C side is the contract of an external function
(`Source.Claim.ScalarExport`, `Contract.Scalar.Export`).

The module imports only `CertiLean.Runtime.Rows.Generate` and `CertiLean.Runtime.Rows.Generate.Signed`: the generated
declarations name their constants by their full names, which the modules that run the commands
import.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

/-- The floating-point types of `lean.h`. -/
inductive FloatType
  /-- `double`, the type of a `Float`. -/
  | float
  /-- `float`, the type of a `Float32`. -/
  | float32
  deriving BEq

namespace FloatType

/-- Both types. -/
def all : List FloatType := [.float, .float32]

/-- The Lean type. -/
def type : FloatType → String
  | .float => "Float"
  | .float32 => "Float32"

/-- The word of the type in the `lean.h` names, which is also its constructor in
`Source.RowKind`. -/
def symbol : FloatType → String
  | .float => "float"
  | .float32 => "float32"

/-- The unsigned word of the bits of a float. -/
def bits : FloatType → Word
  | .float => .uint64
  | .float32 => .uint32

/-- The constant `type.field`, such as `Float.add`, resolved to that declaration. -/
def const (f : FloatType) (field : String) : Ident :=
  mkCIdent (.str (.mkSimple f.type) field)

/-- The other type. -/
def other : FloatType → FloatType
  | .float => .float32
  | .float32 => .float

/-- The Clight type. -/
def clightType (f : FloatType) : Term :=
  mkCIdent (.str `CertiLean.EmitC.ScalarClight
    (if f == .float then "float64Type" else "float32Type"))

/-- The Clight body `name` of the type: `FloatHeaderClight.name` or `Float32HeaderClight.name`. -/
def bodyName (f : FloatType) (name : String) : Ident :=
  mkCIdent (.str (.str `CertiLean.EmitC (f.type ++ "HeaderClight")) name)

/-- The header theorem `name` of the type, such as `Tactic.Header.Float.computes_add`. -/
def headerName (f : FloatType) (name : String) : Name :=
  .str (.str `CertiLean.Tactic.Header f.type) name

end FloatType

/-- A row of the table at the type `f` (module docstring). -/
inductive FloatRow where
  /-- `lean_float_add`, `_sub`, `_mul` or `_div` -/
  | arithmetic (f : FloatType) (name : String)
  /-- `lean_float_negate` -/
  | neg (f : FloatType)
  /-- the comparison `name` by the C function of suffix `symbol`; with a relation, the decision of
  that relation -/
  | comparison (f : FloatType) (name symbol : String) (relation : Option String)
  /-- the conversion of an unsigned word -/
  | ofWord (f : FloatType) (source : Word)
  /-- the conversion of a signed word -/
  | ofSigned (f : FloatType) (source : Signed)
  /-- the cast to an unsigned word -/
  | toWord (f : FloatType) (target : Word)
  /-- the cast to a signed word -/
  | toSigned (f : FloatType) (target : Signed)
  /-- the conversion to the other type -/
  | convert (f : FloatType)

/-- The table: 28 rows for each type and the two conversions between them. -/
def floatRows : List FloatRow :=
  (FloatType.all.flatMap fun f =>
    (["add", "sub", "mul", "div"].map (.arithmetic f)) ++ [.neg f,
      .comparison f "beq" "beq" none, .comparison f "lt" "decLt" none,
      .comparison f "le" "decLe" none, .comparison f "decLt" "decLt" (some "<"),
      .comparison f "decLe" "decLe" (some "≤")] ++
    widths.map (.ofWord f) ++ Signed.compared.map (.ofSigned f) ++
    (widths.filter (· != .usize)).map (.toWord f) ++ Signed.all.map (.toSigned f)) ++
  FloatType.all.map .convert

namespace FloatRow

/-- The Lean function of the row, and the word before its name in the name of the source row. -/
def function : FloatRow → Name × String
  | .arithmetic f name | .comparison f name _ _ => (.str (.mkSimple f.type) name, f.symbol)
  | .neg f => (.str (.mkSimple f.type) "neg", f.symbol)
  | .ofWord f w => (.str (.mkSimple w.type) ("to" ++ f.type), w.symbol)
  | .ofSigned f s => (.str (.mkSimple s.type) ("to" ++ f.type), s.symbol)
  | .toWord f w => (.str (.mkSimple f.type) ("to" ++ w.type), f.symbol)
  | .toSigned f s => (.str (.mkSimple f.type) ("to" ++ s.type), f.symbol)
  | .convert f => (.str (.mkSimple f.type) ("to" ++ f.other.type), f.symbol)

/-- The C function of the row. -/
def symbol : FloatRow → String
  | .arithmetic f name | .comparison f _ name _ => s!"lean_{f.symbol}_{name}"
  | .neg f => s!"lean_{f.symbol}_negate"
  | .ofWord f w => s!"lean_{w.symbol}_to_{f.symbol}"
  | .ofSigned f s => s!"lean_{s.symbol}_to_{f.symbol}"
  | .toWord f w => s!"lean_{f.symbol}_to_{w.symbol}"
  | .toSigned f s => s!"lean_{f.symbol}_to_{s.symbol}"
  | .convert f => s!"lean_{f.symbol}_to_{f.other.symbol}"

/-- The name of the source row: `floatAdd`, `uint8ToFloat` or `floatToUInt8`. -/
def rowName (row : FloatRow) : Name :=
  .mkSimple (row.function.2 ++ row.function.1.getString!.capitalize)

/-- The C names of the parameters of the row in `lean.h` and of its local variable and temporary, in
the order of the identifiers of its body. -/
def names : FloatRow → List String
  | .arithmetic .. | .comparison .. => ["a", "b"]
  | .toWord .. => ["a", compilerTemporary]
  | .toSigned .. => ["a", "result", compilerTemporary]
  | _ => ["a"]

/-- The Clight body of the row over the identifiers `names`. On the LP64 targets the body at
`size_t` is that of `uint64_t` and the body at `ptrdiff_t` that of `int64_t`. -/
def body (row : FloatRow) (names : Array Term) : MacroM Term := do
  match row with
  | .arithmetic f name | .comparison f _ name _ => `($(f.bodyName name) $names*)
  | .neg f => `($(f.bodyName "negate") $names*)
  | .ofWord f w => `($(f.bodyName ("of" ++ w.bodyWord.type)) $names*)
  | .ofSigned f s => `($(f.bodyName ("of" ++ s.fixed.type)) $names*)
  | .toWord f w => `($(mkCIdent `CertiLean.EmitC.FloatCastClight.unsignedCast) $f.clightType
      $(w.constructor `CertiLean.EmitC.FloatCastClight.Target) $names*)
  | .toSigned f s => `($(mkCIdent `CertiLean.EmitC.FloatCastClight.signedCast) $f.clightType
      $(mkCIdent (.str `CertiLean.EmitC.FloatCastClight.SignedTarget s.symbol)) $names*)
  | .convert f => `($(FloatType.float.bodyName (if f == .float then "toFloat32" else "ofFloat32"))
      $names*)

/-- The header theorem of the row, at every bit pattern of its floats. -/
def header : FloatRow → Name
  | .arithmetic f name => f.headerName ("computes_" ++ name)
  | .neg f => f.headerName "computes_negate"
  | .comparison f name _ _ => f.headerName s!"computes_{name}_bits"
  | .ofWord f w => .str (.str `CertiLean.Tactic.Header w.type) ("computes_to" ++ f.type)
  | .ofSigned f s => .str (.str `CertiLean.Tactic.Header s.type) ("computes_to" ++ f.type)
  | .toWord f w => f.headerName s!"computes_to{w.type}_bits"
  | .toSigned f s => f.headerName s!"computes_to{s.type}_bits"
  | .convert f => FloatType.float.headerName
      (if f == .float then "computes_toFloat32" else "computes_ofFloat32")

/-- The source row of the row: the Lean function, the C function, the kinds, and the kernel function
on the bits (module docstring). The rows at `USize` and `ISize` have a result only when
`System.Platform.numBits = 64`. -/
def sourceRow (row : FloatRow) : MacroM Command := do
  let ws := mkIdent `ws
  let first ← `(($ws).1)
  let second ← `(($ws).2.1)
  let unit := mkCIdent `Unit
  let word (w : Word) := mkCIdent (.mkSimple (if w == .usize then "UInt64" else w.type))
  let ofWord (w : Word) := w.constructor `CertiLean.Source.RowKind
  let ofFloat (f : FloatType) := mkCIdent (.str `CertiLean.Source.RowKind f.symbol)
  let read (f : FloatType) (x : Term) : MacroM Term := `($(f.const "ofBits") $x)
  let bits (f : FloatType) (x : Term) : MacroM Term := `($(f.const "toBits") $x)
  let format (name : String) :=
    mkCIdent (.str `CertiLean.CompCert.V318.Concrete.FloatFormat name)
  let (words, arguments, result, value) : Term × Array Ident × Ident × Term ← match row with
    | .arithmetic f name =>
      pure (← `($(word f.bits) × $(word f.bits) × $unit), #[ofFloat f, ofFloat f], ofFloat f,
        ← `(some ($(format name) $first $second)))
    | .neg f =>
      pure (← `($(word f.bits) × $unit), #[ofFloat f], ofFloat f,
        ← `(some ($(format "neg") $first)))
    | .comparison f name _ relation =>
      let truth ← match relation with
        | some relation => `(decide $(← relationTerm relation (← read f first) (← read f second)))
        | none => `($(f.const name) $(← read f first) $(← read f second))
      pure (← `($(word f.bits) × $(word f.bits) × $unit), #[ofFloat f, ofFloat f], ofWord .uint8,
        ← `(some ($(mkCIdent ``Bool.toUInt8) $truth)))
    | .ofWord f w =>
      let argument ← if w == .usize then `($(mkCIdent ``UInt64.toUSize) $first) else pure first
      let value ← bits f (← `($(w.const ("to" ++ f.type)) $argument))
      pure (← `($(word w) × $unit), #[ofWord w], ofFloat f, ← if w == .usize then
          `(if $(mkCIdent ``System.Platform.numBits) = 64 then some $value else none)
        else `(some $value))
    | .ofSigned f s =>
      pure (← `($(word s.bits) × $unit), #[ofWord s.bits], ofFloat f,
        ← s.result (← bits f (← `($(s.const ("to" ++ f.type)) $(← s.ofWord first)))))
    | .toWord f w =>
      pure (← `($(word f.bits) × $unit), #[ofFloat f], ofWord w,
        ← `(some ($(f.const ("to" ++ w.type)) $(← read f first))))
    | .toSigned f s =>
      pure (← `($(word f.bits) × $unit), #[ofFloat f], ofWord s.bits,
        ← `(some $(← s.toBits (← `($(f.const ("to" ++ s.type)) $(← read f first))))))
    | .convert f =>
      let conversion := mkCIdent (.str `CertiLean.CompCert.V318.Concrete.Binary64
        (if f == .float then "toSingle" else "ofSingle"))
      pure (← `($(word f.bits) × $unit), #[ofFloat f], ofFloat f.other,
        ← `(some ($conversion $first)))
  let platform : Bool := match row with
    | .ofWord _ w => w == .usize
    | .ofSigned _ s => s.platform
    | _ => false
  let note := match row with
    | .arithmetic f _ | .neg f => s!": the operation of CompCert on the bits, which reads as the \
        Lean function through `{f.type}.ofBits`"
    | .convert _ => ": the C conversion of the bits, since the Lean function is opaque"
    | _ => if platform then ", on 64-bit targets (`System.Platform.numBits = 64`)" else ""
  let doc := docComment
    s!"The row of `{row.function.1}`, the `lean.h` function `{row.symbol}`{note}."
  `(command| $doc:docComment def $(mkIdent row.rowName) : $(mkCIdent `CertiLean.Source.Row) :=
      { name := $(quote row.function.1), symbol := $(quote row.symbol),
        arguments := [$arguments,*], result := $result,
        eval := fun ($ws : $words) => $value })

end FloatRow

/-- A function of the runtime library on one scalar at the type `f` (module docstring). -/
inductive FloatExport where
  /-- the bits of a float, `lean_float_to_bits`: `Float.toBits`, or the projection `Float.toModel` -/
  | toBits (f : FloatType) (name : String)
  /-- the float of some bits, `lean_float_of_bits`: `Float.ofBits`, or the constructor
  `Float.ofModel` -/
  | ofBits (f : FloatType) (name : String)
  /-- the test `isNaN`, `isFinite` or `isInf` -/
  | test (f : FloatType) (name : String)

/-- The table: seven functions for each type. -/
def floatExports : List FloatExport :=
  FloatType.all.flatMap fun f =>
    [.toBits f "toBits", .toBits f "toModel", .ofBits f "ofBits", .ofBits f "ofModel",
      .test f "isNaN", .test f "isFinite", .test f "isInf"]

namespace FloatExport

/-- The type of the function. -/
def type : FloatExport → FloatType
  | .toBits f _ | .ofBits f _ | .test f _ => f

/-- The name of the function in the namespace of its type. -/
def field : FloatExport → String
  | .toBits _ name | .ofBits _ name | .test _ name => name

/-- The C function of the row. -/
def symbol : FloatExport → String
  | .toBits f _ => s!"lean_{f.symbol}_to_bits"
  | .ofBits f _ => s!"lean_{f.symbol}_of_bits"
  | .test f name => s!"lean_{f.symbol}_{name.toLower}"

/-- The name of the source row: `floatToBits` or `float32IsNaN`. -/
def rowName (row : FloatExport) : Name :=
  .mkSimple (row.type.symbol ++ row.field.capitalize)

/-- The source row of the function: the Lean function on the float that `Float.ofBits` reads from the
bits, with a `Float` result given by its bits `Float.toBits`. A `Float.Model` is passed as its bits,
so `toModel` returns the bits of the model, and `ofModel` takes them: on the bits of a model `m`,
`Float.ofBits` is `Float.ofModel m`. -/
def sourceRow (row : FloatExport) : MacroM Command := do
  let f := row.type
  let ws := mkIdent `ws
  let word := mkCIdent (.mkSimple f.bits.type)
  let bits := f.bits.constructor `CertiLean.Source.RowKind
  let byte := (Word.uint8).constructor `CertiLean.Source.RowKind
  let float := mkCIdent (.str `CertiLean.Source.RowKind f.symbol)
  let read ← `($(f.const "ofBits") ($ws).1)
  let (argument, result, value) : Ident × Ident × Term ← match row with
    | .toBits _ "toModel" =>
      let modelBits := mkCIdent (.str (.str (.mkSimple f.type) "Model") "toBits")
      pure (float, bits, ← `($modelBits ($(f.const "toModel") $read)))
    | .toBits .. => pure (float, bits, ← `($(f.const "toBits") $read))
    | .ofBits .. => pure (bits, float, ← `($(f.const "toBits") $read))
    | .test _ name =>
      pure (float, byte, ← `($(mkCIdent ``Bool.toUInt8) ($(f.const name) $read)))
  let doc := docComment
    s!"The row of `{f.type}.{row.field}`, the exported function `{row.symbol}`."
  `(command| $doc:docComment def $(mkIdent row.rowName) : $(mkCIdent `CertiLean.Source.Row) :=
      { name := $(quote (Name.str (.mkSimple f.type) row.field)), symbol := $(quote row.symbol),
        arguments := [$argument], result := $result,
        eval := fun ($ws : $word × $(mkCIdent `Unit)) => some $value })

end FloatExport

/-- `float_export_source_rows` declares the source rows of `floatExports` in the current namespace
(`Source.Exports`). -/
elab "float_export_source_rows" : command => do
  for row in floatExports do
    elabCommand (← liftMacroM row.sourceRow)

/-- `float_export_ops` declares the operations of `floatExports` in the current namespace
(`Source.Model`): the type `ScalarOp`, whose constructors have the names of the source rows, the list
`ScalarOp.all` in the order of the table, and the source row `ScalarOp.row` of an operation. -/
elab "float_export_ops" : command => do
  let op := mkIdent `ScalarOp
  let names := floatExports.toArray.map fun row => mkIdent row.rowName
  let ops := floatExports.toArray.map fun row =>
    mkCIdent (`CertiLean.Source.Model.ScalarOp ++ row.rowName)
  let rows := floatExports.toArray.map fun row => mkCIdent (`CertiLean.Source.Exports ++ row.rowName)
  elabCommand (← `(
    /-- An exported function on scalars, by the name of its row in `Source.Exports`. -/
    inductive $op where
      $[| $names:ident]*
      deriving DecidableEq))
  elabCommand (← `(
    /-- The exported functions, in the order of the table. -/
    def $(mkIdent `ScalarOp.all) : List $op := [$ops,*]))
  elabCommand (← `(
    /-- The source row of an exported function. -/
    def $(mkIdent `ScalarOp.row) : $op → $(mkCIdent `CertiLean.Source.Row)
      $[| $ops => $rows]*))

/-- `float_source_rows` declares the source rows of `floatRows` in the current namespace
(`Source.Rows`). -/
elab "float_source_rows" : command => do
  for row in floatRows do
    elabCommand (← liftMacroM row.sourceRow)

/-- `float_rows%` is the list of the source rows of `floatRows`, in the order of the table. -/
syntax "float_rows%" : term

macro_rules
  | `(float_rows%) => do
    let rows : Array Term := floatRows.toArray.map fun row =>
      mkCIdent (`CertiLean.Source.Rows ++ row.rowName)
    `([$rows,*])

/-- `float_definitions%` is the list of the entries of the lowering table for the C functions of
`floatRows`, in the order of the table: the symbol, the C names `FloatRow.names`, and the body
`FloatRow.body` over a naming `ident` of these names. The decisions `decLt` and `decLe` have the C
functions of `lt` and `le` and no entry of their own. -/
syntax "float_definitions%" : term

macro_rules
  | `(float_definitions%) => do
    let ident := mkIdent `ident
    let functions := floatRows.filter fun
      | .comparison _ _ _ (some _) => false
      | _ => true
    let entries ← functions.toArray.mapM fun row => do
      `($(mkCIdent `CertiLean.EmitC.UIntHeaderClight.Definition.mk) $(quote row.symbol)
          $(quote row.names)
          fun $ident => $(← row.body (← row.names.toArray.mapM fun c => `($ident $(quote c)))))
    `([$entries,*])

end CertiLean.Tactic.Header.Generate
