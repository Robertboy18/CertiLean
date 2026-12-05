/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Generate

/-!
# The signed header rows, generated from the signed types and the operations

`lean.h` passes an `Int8`, `Int16`, `Int32` or `Int64` as the unsigned word of its bits
(`Int8.toUInt8`, …, `Int64.toUInt64`). The commands of this module declare, in the current
namespace, the header theorems of a signed type, each with its attribute `@[header_row]`:

* `signed_header_theorems Int8` (and `Int16`, `Int32`, `Int64`): `computes_add`, `computes_sub`,
  `computes_mul` and `computes_neg`, whose `lean.h` functions are the unsigned bodies on the bits;
  each is the theorem of `Tactic.Header.Unsigned` at the width of the bits
  (`UIntType.computes_add` …), as in `Tactic.Header.Signed`;
* `signed_conversion_header_theorems Int8 := proof`: `computes_toInt16`, `computes_toInt32` and
  `computes_toInt64` (the conversions to the three other signed types), whose `lean.h` functions
  are `SignedHeaderClight.conversion` at the Clight types of the two words, each proved by `proof`,
  as in `Tactic.Header.SignedConversion`;
* `bool_signed_header_theorems := proof`: `computes_toInt8` … `computes_toInt64` of the
  conversions of a `Bool` to the signed types, whose `lean.h` functions are
  `BoolHeaderClight.toSigned` at the Clight type of the signed word, each proved by `proof`, as in
  `Tactic.Header.Bool`.

and, for the comparisons `decEq`, `decLt` and `decLe` of the signed types of `Signed.compared`
(`signedComparisons`), `signed_compare_source_rows` declares their source rows
`Source.Rows.int8DecEq` … `Source.Rows.isizeDecLe`, `signed_compare_rows%` lists them, and
`signed_compare_definitions%` lists their entries of the lowering table
`UIntHeaderClight.definitions`, with the Clight bodies `signedCompareBody` (the header theorems
are those of `Tactic.Header.SignedCompare`).

For the bitwise operations `land`, `lor`, `xor` and `complement` of the same types
(`signedBitwiseRows`), `signed_bitwise_source_rows` declares their source rows
`Source.Rows.int8Land` … `Source.Rows.isizeComplement`, `signed_bitwise_rows%` lists them, and
`signed_bitwise_definitions%` lists their entries of `UIntHeaderClight.definitions`, with the
Clight bodies `signedBitwiseBody` (the header theorems are those of
`Tactic.Header.SignedBitwise`, which `signed_bitwise_header_theorems` generates from the same
table). The same table holds the shifts `shiftLeft` and `shiftRight` of `Int8` … `ISize`
(`signedShiftRows`, the rows `Source.Rows.int8ShiftLeft` … `Source.Rows.isizeShiftRight`, with the
bodies `SignedHeaderClight.shiftLeft` and `SignedHeaderClight.shiftRight`, and at `ISize`, whose
bodies take the shift amount modulo `sizeof(ptrdiff_t) * 8`, `SignedHeaderClight.sizeShiftLeft`
and `SignedHeaderClight.sizeShiftRight`; their header theorems are those of
`Tactic.Header.SignedShift`, which `signed_shift_header_theorems` generates from
`signedShiftOperations`, and of `Tactic.Header.SizeShift` at `ISize`).

`ISize` (`Signed.isize`) is a signed type of the comparisons and the bitwise operations, and of
the rows of `ISize` as the 64-bit word below (`wordRows`), and a type of 64-bit targets
(`Signed.platform`): its bits are a `size_t` word, a `UInt64` (`Source.ScalarKind.Word`), whose
`ISize` is `ISize.ofUSize (UInt64.toUSize w)`, so the kernel function of its rows is `none`
unless `System.Platform.numBits = 64`, and its theorems take that premise. Their bodies are those
of `Int64` (`Signed.fixed`): `ptrdiff_t` and `size_t` are `long` and `unsigned long` on the LP64
targets.

For the 12 rows of `ISize` as the 64-bit word (`wordRows`, `WordRow`: `lean_isize_add`, `_sub`,
`_mul`, `_neg`, `lean_intN_to_isize` and `lean_isize_to_intN`), `isize_word_source_rows`
declares their source rows `Source.Rows.isizeAdd` … `Source.Rows.isizeToInt64`,
`isize_word_rows%` lists them and `isize_word_definitions%` lists their entries of
`UIntHeaderClight.definitions`, with the Clight bodies `WordRow.body` (the header theorems are
those of `Tactic.Header.SignedWord`, which `isize_word_header_theorems` generates from the same
table).

The module imports only `Tactic.Header.Generate` (and so `Lean`): the generated declarations
name their constants by their full names, which the modules that run the commands import.
-/

namespace LeanCodegen.Tactic.Header.Generate

open Lean Elab Command

/-- A signed type of `lean.h`: `type` is the Lean type, `symbol` the word in the `lean.h` names,
and `bits` the unsigned word of its bits (`Int8.toUInt8` maps an `Int8` to its `UInt8`). -/
structure Signed where
  type : String
  symbol : String
  bits : Word
  deriving BEq

namespace Signed

/-- `int8_t`, passed as the `uint8_t` of its bits. -/
def int8 : Signed := ⟨"Int8", "int8", .uint8⟩

/-- `int16_t`, passed as the `uint16_t` of its bits. -/
def int16 : Signed := ⟨"Int16", "int16", .uint16⟩

/-- `int32_t`, passed as the `uint32_t` of its bits. -/
def int32 : Signed := ⟨"Int32", "int32", .uint32⟩

/-- `int64_t`, passed as the `uint64_t` of its bits. -/
def int64 : Signed := ⟨"Int64", "int64", .uint64⟩

/-- `ptrdiff_t`, passed as the `size_t` of its bits: a type of 64-bit targets only
(`platform`). -/
def isize : Signed := ⟨"ISize", "isize", .usize⟩

/-- The signed types of the table. -/
def all : List Signed := [.int8, .int16, .int32, .int64]

/-- The signed types of the comparisons: those of the table and `ISize`. -/
def compared : List Signed := all ++ [.isize]

/-- The signed type of `types` named `type` (`Int8` ... `Int64` in the table). -/
def find? (type : Name) (types : List Signed := all) : Option Signed :=
  types.find? (·.type == type.toString)

/-- Whether the rows of the signed type are rows of 64-bit targets only: its bits are a `size_t`
(`ISize`), and its theorems assume `System.Platform.numBits = 64`. -/
def platform (s : Signed) : Bool :=
  s.bits == .usize

/-- The signed type of the table with the bodies of `s` on the LP64 targets: `Int64` for a type
of 64-bit targets (`ISize`, whose `ptrdiff_t` is `long`), `s` itself otherwise. -/
def fixed (s : Signed) : Signed :=
  if s.platform then .int64 else s

/-- The constant `type.field`, such as `Int8.add`, resolved to that declaration. -/
def const (s : Signed) (field : String) : Ident :=
  mkCIdent (.str (.mkSimple s.type) field)

/-- The bits `Int8.toUInt8 x` (at `Int8`) of the word `x` of type `s.type`. -/
def toBits (s : Signed) (x : Term) : MacroM Term :=
  `($(s.const ("to" ++ s.bits.type)) $x)

/-- The value `Word.value` of the bits of the word `x` of type `s.type`, passed to or returned by
a Clight body. -/
def value (s : Signed) (x : Term) : MacroM Term := do
  s.bits.value (← s.toBits x)

/-- The Clight type of the unsigned word of the bits (`uint8_t` at `Int8`). -/
def unsignedType (s : Signed) : Term :=
  match s.bits.kind with
  | "uint32" => mkCIdent `LeanCodegen.EmitC.ScalarClight.uint32Type
  | kind => mkCIdent (.str `LeanCodegen.EmitC.ScalarClight (kind ++ "Type"))

/-- The Clight type of the signed word (`int8_t` at `Int8`). -/
def signedType (s : Signed) : MacroM Term :=
  match s.symbol with
  | "int8" => pure (mkCIdent `LeanCodegen.EmitC.BoolHeaderClight.int8Type)
  | "int16" => pure (mkCIdent `LeanCodegen.EmitC.BoolHeaderClight.int16Type)
  | "int32" => pure (mkCIdent `LeanCodegen.EmitC.ScalarClight.signedIntType)
  | _ => `($(mkCIdent `LeanCodegen.CompCert.V318.Clight.CType.long) .signed
      $(mkCIdent `LeanCodegen.CompCert.V318.Clight.noAttr))

end Signed

/-- The Clight operation of the relation `relation` of a comparison of the table: `==` for `=`,
`<` for `<` and `<=` for `≤`. -/
def comparisonOperation (relation : String) : Ident :=
  mkCIdent (.str `LeanCodegen.CompCert.V318.Clight.BinaryOperation
    (match relation with | "=" => "equal" | "<" => "less" | _ => "lessEqual"))

/-- The comparisons of the signed types of `Signed.compared`, type by type: each with its
operation `decEq`, `decLt` or `decLe` of the table and its relation. -/
def signedComparisons : List (Signed × Operation × String) :=
  Signed.compared.flatMap fun s => (operations .uint8).filterMap fun op =>
    match op.shape with
    | .comparison relation => some (s, op, relation)
    | _ => none

/-- The Clight body of the comparison of the relation `relation` at the signed type `s`, with the
parameters `first`, `second` and the temporaries `lhs`, `rhs`: `SignedHeaderClight.compare` at the
Clight type of the signed word and the width of the body of the bits (`Word.bodyWord`). -/
def signedCompareBody (s : Signed) (relation : String) (first second lhs rhs : Term) :
    MacroM Term := do
  `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.compare) $(← s.signedType)
      $(s.bits.bodyWord.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width)
      $(comparisonOperation relation) $first $second $lhs $rhs)

/-- The operations of the table that `lean.h` implements at a signed type by the unsigned body
on the bits: `add`, `sub`, `mul` and `neg`, with their premises. -/
def signedOperations : List Operation :=
  (operations .uint8).filter (·.name ∈ ["add", "sub", "mul", "neg"])

/-- The binders `{program} {runtime}` of every header theorem. -/
def modelBinders : MacroM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  pure #[← `(bracketedBinder|
      {$(mkIdent `program) : $(mkCIdent `LeanCodegen.CompCert.V318.Concrete.CheckedProgram)}),
    ← `(bracketedBinder|
      {$(mkIdent `runtime) : $(mkCIdent `LeanCodegen.CompCert.V318.Concrete.Runtime.Interface)})]

/-- The theorem `computes_name` of `name` at the signed type `s` with its attribute
`@[header_row s.type.name "lean_s_symbol"]`, the docstring `text`, the binders, the statement and
the proof. -/
def signedHeaderCommand (s : Signed) (name symbol text : String)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (statement proof : Term) :
    MacroM Command := do
  let cSymbol := s!"lean_{s.symbol}_{symbol}"
  let attr : TSyntax `attr := ⟨mkNode `LeanCodegen.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (.str (.mkSimple s.type) name), Syntax.mkStrLit cSymbol]⟩
  `(command| $(docComment text):docComment @[$attr:attr]
      theorem $(mkIdent (.mkSimple ("computes_" ++ name))) $binders* : $statement := $proof)

/-- The theorem `computes_name` of the operation `op` (binary or unary) at the signed type `s`:
the Clight body of the unsigned operation at the width of the bits, on the bits of the arguments,
returns the bits of the Lean function, by the theorem of `Tactic.Header.Unsigned` at the width. -/
def signedHeaderTheorem (s : Signed) (op : Operation) : MacroM Command := do
  let first := mkIdent `first
  let second := mkIdent `second
  let distinct := mkIdent `distinct
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `LeanCodegen.CompCert.V318.Clight.Ident
  let type := mkCIdent (.mkSimple s.type)
  let width := s.bits.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width
  let uintType := s.bits.constructor `LeanCodegen.EmitC.OfNatClight.Kind
  let body := mkCIdent (.str `LeanCodegen.EmitC.UIntHeaderClight op.name)
  let generic := mkCIdent (.str `LeanCodegen.Tactic.Header.UIntType ("computes_" ++ op.name))
  let computes := mkCIdent `LeanCodegen.Runtime.Header.Inline.Computes
  let function := s.const op.name
  let premise : Array Term ← match op.premise with
    | .none => pure #[]
    | .trivial => pure #[← `(trivial)]
    | .decide => pure #[← `(by decide)]
    | .numBits => Macro.throwError s!"{s.type}.{op.name} has no premise"
  let program := mkIdent `program
  let runtime := mkIdent `runtime
  match op.shape with
  | .binary =>
    signedHeaderCommand s op.name op.symbol
      s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` and `b` returns the bits of \
        `{s.type}.{op.name} a b`."
      ((← modelBinders) ++ #[← `(bracketedBinder| {$first $second : $ident}),
        ← `(bracketedBinder| ($distinct : $first ≠ $second)),
        ← `(bracketedBinder| ($a $b : $type))])
      (← `($computes $program $runtime ($body $width $first $second)
        [$(← s.value a), $(← s.value b)] $(← s.value (← `($function $a $b)))))
      (← `($generic $uintType $premise* $distinct $(← s.toBits a) $(← s.toBits b)))
  | .unary =>
    signedHeaderCommand s op.name op.symbol
      s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` returns the bits of \
        `{s.type}.{op.name} a`."
      ((← modelBinders) ++ #[← `(bracketedBinder| {$first : $ident}),
        ← `(bracketedBinder| ($a : $type))])
      (← `($computes $program $runtime ($body $width $first) [$(← s.value a)]
        $(← s.value (← `($function $a)))))
      (← `($generic $uintType $premise* $(← s.toBits a)))
  | _ => Macro.throwError s!"{s.type}.{op.name} is neither binary nor unary"

/-- The theorem `computes_toIntM` of the conversion of the signed type `s` to the signed type
`target`: the Clight body `SignedHeaderClight.conversion` at the Clight types of the two words,
on the bits of `a`, returns the bits of `s.toIntM a`, proved by `proof`. -/
def signedConversionTheorem (s target : Signed) (proof : Term) : MacroM Command := do
  let first := mkIdent `first
  let a := mkIdent `a
  let ident := mkCIdent `LeanCodegen.CompCert.V318.Clight.Ident
  let computes := mkCIdent `LeanCodegen.Runtime.Header.Inline.Computes
  let body := mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.conversion
  let width := target.bits.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width
  let name := "to" ++ target.type
  signedHeaderCommand s name ("to_" ++ target.symbol)
    s!"`lean_{s.symbol}_to_{target.symbol}` on the bits of `a` returns the bits of \
      `{s.type}.{name} a`."
    ((← modelBinders) ++ #[← `(bracketedBinder| {$first : $ident}),
      ← `(bracketedBinder| ($a : $(mkCIdent (.mkSimple s.type))))])
    (← `($computes $(mkIdent `program) $(mkIdent `runtime)
      ($body $(s.unsignedType) $(← s.signedType) $(← target.signedType) $width $first)
      [$(← s.value a)] $(← target.value (← `($(s.const name) $a)))))
    proof

/-- `signed_header_theorems Int8` declares the header theorems `computes_add`, `computes_sub`,
`computes_mul` and `computes_neg` of the signed type `Int8` (or `Int16`, `Int32`, `Int64`) in the
current namespace, each with its attribute `@[header_row]`. -/
elab "signed_header_theorems " type:ident : command => do
  let some s := Signed.find? type.getId
    | throwErrorAt type "{type.getId} is not a signed type of the table (Int8, Int16, Int32, Int64)"
  for op in signedOperations do
    elabCommand (← liftMacroM (signedHeaderTheorem s op))

/-- `signed_conversion_header_theorems Int8 := proof` declares the header theorems
`computes_toInt16`, `computes_toInt32` and `computes_toInt64` of the conversions of the signed type
`Int8` (or `Int16`, `Int32`, `Int64`) to the other signed types, in the order of the widths, in the
current namespace, each with its attribute `@[header_row]` and the proof `proof`. -/
elab "signed_conversion_header_theorems " type:ident " := " proof:term : command => do
  let some s := Signed.find? type.getId
    | throwErrorAt type "{type.getId} is not a signed type of the table (Int8, Int16, Int32, Int64)"
  for target in Signed.all.filter (· != s) do
    elabCommand (← liftMacroM (signedConversionTheorem s target proof))

/-- The theorem `computes_toIntM` of the conversion of a `Bool` to the signed type `target`: the
Clight body `BoolHeaderClight.toSigned` at the Clight type of the signed word, on the `uint8_t`
of `b`, returns the bits of `Bool.toIntM b`, proved by `proof`. -/
def boolSignedTheorem (target : Signed) (proof : Term) : MacroM Command := do
  let first := mkIdent `first
  let b := mkIdent `b
  let name := "to" ++ target.type
  let cSymbol := s!"lean_bool_to_{target.symbol}"
  let attr : TSyntax `attr := ⟨mkNode `LeanCodegen.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (.str `Bool name), Syntax.mkStrLit cSymbol]⟩
  let binders := (← modelBinders) ++
    #[← `(bracketedBinder| {$first : $(mkCIdent `LeanCodegen.CompCert.V318.Clight.Ident)}),
      ← `(bracketedBinder| ($b : $(mkCIdent `Bool)))]
  let statement ← `($(mkCIdent `LeanCodegen.Runtime.Header.Inline.Computes) $(mkIdent `program)
    $(mkIdent `runtime)
    ($(mkCIdent `LeanCodegen.EmitC.BoolHeaderClight.toSigned) $(← target.signedType)
      $(target.bits.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width) $first)
    [$(← Word.uint8.value (← `($(mkCIdent `Bool.toUInt8) $b)))]
    $(← target.value (← `($(mkCIdent (.str `Bool name)) $b))))
  `(command| $(docComment s!"`{cSymbol}` on `b` returns the bits of `Bool.{name} b`."):docComment
      @[$attr:attr] theorem $(mkIdent (.mkSimple ("computes_" ++ name))) $binders* :
        $statement := $proof)

/-- `bool_signed_header_theorems := proof` declares the header theorems `computes_toInt8`,
`computes_toInt16`, `computes_toInt32` and `computes_toInt64` of the conversions of a `Bool` to
the signed types, in the current namespace, each with its attribute `@[header_row]` and the proof
`proof`. -/
elab "bool_signed_header_theorems " " := " proof:term : command => do
  for target in Signed.all do
    elabCommand (← liftMacroM (boolSignedTheorem target proof))

/-- The name of the source row of the operation `op` at the signed type `s`, such as `int8DecEq`
(a comparison) or `int8Land` (a bitwise operation). -/
def signedCompareRowName (s : Signed) (op : Operation) : Name :=
  .mkSimple (s.symbol ++ op.name.capitalize)

/-- The signed value of the word `w` of a source row of the signed type `s`: `Int8.ofUInt8 w` at
`Int8` (…, `Int64.ofUInt64 w`), and `ISize.ofUSize (UInt64.toUSize w)` for the `size_t` word `w`
of an `ISize` (a `UInt64`, `Source.ScalarKind.Word`). -/
def Signed.ofWord (s : Signed) (w : Term) : MacroM Term :=
  if s.platform then `($(s.const ("of" ++ s.bits.type)) ($(mkCIdent ``UInt64.toUSize) $w))
  else `($(s.const ("of" ++ s.bits.type)) $w)

/-- The result `some word` of the kernel function of a source row of the signed type `s`, and
`if System.Platform.numBits = 64 then some word else none` at a type of 64-bit targets
(`Signed.platform`, `ISize`). -/
def Signed.result (s : Signed) (word : Term) : MacroM Term :=
  if s.platform then
    `(if $(mkCIdent ``System.Platform.numBits) = 64 then some $word else none)
  else `(some $word)

/-- The source row of the comparison `op` of the relation `relation` at the signed type `s`: the
extern (`Int8.decEq` at `Int8`), the symbol (`lean_int8_dec_eq`), two words of the bits and a
`uint8_t` result, and the kernel function, the `uint8_t` of the decision of the relation on the
signed values of the bits (`Signed.ofWord`, with the result only when
`System.Platform.numBits = 64` at `ISize`, `Signed.result`). -/
def signedCompareSourceRow (s : Signed) (op : Operation) (relation : String) :
    MacroM Command := do
  let ws := mkIdent `ws
  let bits := mkCIdent (.mkSimple (if s.platform then "UInt64" else s.bits.type))
  let kind (w : Word) := w.constructor `LeanCodegen.Source.ScalarKind
  let decision ← relationTerm relation (← s.ofWord (← `(($ws).1))) (← s.ofWord (← `(($ws).2.1)))
  let result ← s.result (← `($(mkCIdent ``Bool.toUInt8) (decide $decision)))
  let symbol := s!"lean_{s.symbol}_{op.symbol}"
  let doc := docComment s!"The row of `{s.type}.{op.name}`, the `lean.h` function `{symbol}`\
    {if s.platform then ", on 64-bit targets (`System.Platform.numBits = 64`)" else ""}."
  `(command| $doc:docComment def $(mkIdent (signedCompareRowName s op)) :
      $(mkCIdent `LeanCodegen.Source.Row) :=
      { name := $(quote (Name.str (.mkSimple s.type) op.name)), symbol := $(quote symbol),
        arguments := [$(kind s.bits), $(kind s.bits)], result := $(kind .uint8),
        eval := fun ($ws : $bits × $bits × $(mkCIdent `Unit)) => $result })

/-- `signed_compare_source_rows` declares the source rows `int8DecEq`, `int8DecLt`, `int8DecLe`,
…, `int64DecLe`, `isizeDecEq`, `isizeDecLt`, `isizeDecLe` of the comparisons of the signed types
(`signedComparisons`), in the current namespace (`Source.Rows`). -/
elab "signed_compare_source_rows" : command => do
  for (s, op, relation) in signedComparisons do
    elabCommand (← liftMacroM (signedCompareSourceRow s op relation))

/-- `signed_compare_rows%` is the list of the source rows of the comparisons of the signed types,
in the order of `signed_compare_source_rows`. -/
syntax "signed_compare_rows%" : term

macro_rules
  | `(signed_compare_rows%) => do
    let rows : Array Term := signedComparisons.toArray.map fun (s, op, _) =>
      mkCIdent (`LeanCodegen.Source.Rows ++ signedCompareRowName s op)
    `([$rows,*])

/-- `signed_compare_definitions%` is the list of the entries of the lowering table of the
comparisons of the signed types, in the order of `signed_compare_source_rows`: the symbol, the C
names `a1`, `a2` of the parameters and `lhs`, `rhs` of the temporaries, and the body
`signedCompareBody` over a naming `ident` of these names. -/
syntax "signed_compare_definitions%" : term

macro_rules
  | `(signed_compare_definitions%) => do
    let ident := mkIdent `ident
    let name (c : String) : MacroM Term := `($ident $(quote c))
    let entries ← signedComparisons.toArray.mapM fun (s, op, relation) => do
      `($(mkCIdent `LeanCodegen.EmitC.UIntHeaderClight.Definition.mk)
          $(quote s!"lean_{s.symbol}_{op.symbol}") ["a1", "a2", "lhs", "rhs"]
          fun $ident => $(← signedCompareBody s relation (← name "a1") (← name "a2")
            (← name "lhs") (← name "rhs")))
    `([$entries,*])

/-! ## The bitwise operations -/

/-- The bitwise operations of the table that `lean.h` implements at a signed type by the
operation on the casts of the bits to the signed type: `land`, `lor`, `xor` and `complement`. -/
def signedBitwiseOperations : List Operation :=
  (operations .uint8).filter (·.name ∈ ["land", "lor", "xor", "complement"])

/-- The C name `and`, `or`, `xor` or `not` of the bitwise operation `land`, `lor`, `xor` or
`complement`: that of its Clight operation (`Clight.BinaryOperation.and`, …) and of the lemma
`ISize.toInt64_and` (…, `ISize.toInt64_not`). -/
def bitwiseName (name : String) : String :=
  match name with | "land" => "and" | "lor" => "or" | "xor" => "xor" | _ => "not"

/-- The shifts of the table: `shiftLeft` and `shiftRight`, whose `lean.h` bodies at a signed type
reduce the shift amount by the signed remainder (`(((intN_t)a2 % N) + N) % N`). -/
def signedShiftOperations : List Operation :=
  (operations .uint8).filter (·.name ∈ ["shiftLeft", "shiftRight"])

/-- The shifts of the signed types of `Signed.compared`, type by type: the 10 rows
`lean_int8_shift_left` … `lean_isize_shift_right`. The bodies of `ISize` take the shift amount
modulo `sizeof(ptrdiff_t) * 8` (`SignedHeaderClight.sizeShiftLeft`, `sizeShiftRight`). -/
def signedShiftRows : List (Signed × Operation) :=
  Signed.compared.flatMap fun s => signedShiftOperations.map (s, ·)

/-- The operation `abs` of the signed types (`Int8.abs` … `ISize.abs`), `lean_intN_abs`: one
word, the result a word. -/
def absOperation : Operation :=
  { name := "abs", symbol := "abs", shape := .unary, premise := .none }

/-- The absolute values of the signed types of `Signed.compared`, the one table of the family: the
5 rows `lean_int8_abs` … `lean_isize_abs`. -/
def signedAbsRows : List (Signed × Operation) :=
  Signed.compared.map (·, absOperation)

/-- The divisions of the table: `div` and `mod`, whose `lean.h` bodies at a signed type return `0`
or the dividend at a zero divisor. -/
def signedDivisionOperations : List Operation :=
  (operations .uint8).filter (·.name ∈ ["div", "mod"])

/-- The divisions of the signed types of `Signed.compared`, type by type, the one table of the
family: the 10 rows `lean_int8_div`, `lean_int8_mod` … `lean_isize_mod`. -/
def signedDivisionRows : List (Signed × Operation) :=
  Signed.compared.flatMap fun s => signedDivisionOperations.map (s, ·)

/-- The signed type of the operands of `div` and `mod` at `s` in `lean.h`: `int16_t` at `int8_t`,
`int32_t` at `int16_t` and `int64_t` at `int32_t` (`SignedHeaderClight.widened`), and `none` at
`int64_t` and `ptrdiff_t`, whose bodies check `INT64_MIN / -1` (`SignedHeaderClight.checked`). -/
def Signed.wide (s : Signed) : Option Signed :=
  match s.symbol with
  | "int8" => some .int16
  | "int16" => some .int32
  | "int32" => some .int64
  | _ => none

/-- The rows of the signed types generated from one table per family: the bitwise operations of
`Signed.compared`, type by type, then the shifts `signedShiftRows`, the absolute values
`signedAbsRows` and the divisions `signedDivisionRows`: the 20 rows `lean_int8_land` …
`lean_isize_complement`, the 10 rows `lean_int8_shift_left` … `lean_isize_shift_right`, the 5 rows
`lean_int8_abs` … `lean_isize_abs` and the 10 rows `lean_int8_div` … `lean_isize_mod`. -/
def signedBitwiseRows : List (Signed × Operation) :=
  Signed.compared.flatMap (fun s => signedBitwiseOperations.map (s, ·)) ++ signedShiftRows ++
    signedAbsRows ++ signedDivisionRows

/-- The C name of the temporary of the compiler: of the conditional of `abs`, of the `&&` of `div`
and `mod` at `int64_t` and `ptrdiff_t`, and (as `UIntHeaderClight.temporaryName`) of the
conditional of the unsigned `div` and `mod` and of the calls of the unsigned `toNat`. -/
def compilerTemporary : String := "lean_header_temporary"

/-- The C names of the parameters and temporaries of the `lean.h` body of the bitwise operation
or shift `op`: `a1`, `a2`, `lhs` and `rhs` for `land`, `lor`, `xor` and `shiftRight`, `a1`, `a2`
and `rhs` for `shiftLeft`, `a` and `arg` for `complement`. -/
def signedBitwiseNames (op : Operation) : List String :=
  if op.shape matches .unary then ["a", "arg"]
  else if op.name == "shiftLeft" then ["a1", "a2", "rhs"]
  else ["a1", "a2", "lhs", "rhs"]

/-- The C names of the parameters and temporaries of the `lean.h` body of the operation `op` of
`signedBitwiseRows` at the signed type `s`: `a` and `compilerTemporary` for `abs`; `a1`, `a2`,
`lhs`, `rhs` and `compilerTemporary` for `div` and `mod` at `Int64` and `ISize`; `a1`, `a2`, `lhs`,
`size` and `rhs` for `shiftRight` and `a1`, `a2`, `size` and `rhs` for `shiftLeft` at `ISize`;
otherwise the names `signedBitwiseNames op` (`div` and `mod` at `Int8` … `Int32` have those of
`land`). -/
def signedRowNames (s : Signed) (op : Operation) : List String :=
  if op.name == "abs" then ["a", compilerTemporary]
  else if (op.shape matches .divisor) && s.wide.isNone then
    ["a1", "a2", "lhs", "rhs", compilerTemporary]
  else if s.platform && op.name == "shiftRight" then ["a1", "a2", "lhs", "size", "rhs"]
  else if s.platform && op.name == "shiftLeft" then ["a1", "a2", "size", "rhs"]
  else signedBitwiseNames op

/-- The Clight body of the bitwise operation or shift `op` at the signed type `s`, with the
parameters and temporaries `names` (`first`, `second`, `lhs`, `rhs` for `land`, `lor`, `xor` and
`shiftRight`; `first`, `second`, `rhs` for `shiftLeft`; `first`, `arg` for `complement`, as in
`signedRowNames`): `SignedHeaderClight.bitwise` at the operation `bitwiseName`,
`SignedHeaderClight.complement`, `SignedHeaderClight.shiftLeft` or
`SignedHeaderClight.shiftRight`, at the Clight type of the signed word and the width of the body
of the bits (`Word.bodyWord`), and at `ISize` `SignedHeaderClight.sizeShiftLeft` or
`SignedHeaderClight.sizeShiftRight` with the names of `signedRowNames`, the temporary `size`
included; `SignedHeaderClight.abs` (`first`, the temporary) for `abs`; and
for `div` and `mod` `SignedHeaderClight.widened` at the type `Signed.wide` of the operands, or
`SignedHeaderClight.checked` (`first`, `second`, `lhs`, `rhs`, the temporary) at `Int64` and
`ISize`. -/
def signedBitwiseBody (s : Signed) (op : Operation) (names : Array Term) : MacroM Term := do
  let width := s.bits.bodyWord.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width
  let operation := mkCIdent (.str `LeanCodegen.CompCert.V318.Clight.BinaryOperation op.name)
  if op.name == "abs" then
    `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.abs) $(← s.signedType) $width $names*)
  else if op.shape matches .divisor then
    match s.wide with
    | some wide =>
      `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.widened) $(← s.signedType)
          $(← wide.signedType) $width $operation $names*)
    | none => `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.checked) $operation $names*)
  else if op.name ∈ ["shiftLeft", "shiftRight"] then
    if s.platform then
      `($(mkCIdent (.str `LeanCodegen.EmitC.SignedHeaderClight
          ("size" ++ op.name.capitalize))) $names*)
    else
      `($(mkCIdent (.str `LeanCodegen.EmitC.SignedHeaderClight op.name)) $(← s.signedType) $width
          $names*)
  else if op.shape matches .unary then
    `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.complement) $(← s.signedType) $width
        $names*)
  else
    `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.bitwise) $(← s.signedType) $width
        $(mkCIdent (.str `LeanCodegen.CompCert.V318.Clight.BinaryOperation (bitwiseName op.name)))
        $names*)

/-- The source row of the bitwise operation `op` at the signed type `s`: the extern (`Int8.land`
at `Int8`), the symbol (`lean_int8_land`), the words of the bits of the arguments (two, one for
`complement`) and of the result, and the kernel function, the bits of the operation on the signed
values of the words (`Signed.ofWord`); at `ISize` the bits of the result are the `size_t` word
`r.toUSize.toUInt64`, with the result only when `System.Platform.numBits = 64`
(`Signed.result`). -/
def signedBitwiseSourceRow (s : Signed) (op : Operation) : MacroM Command := do
  let ws := mkIdent `ws
  let bits := mkCIdent (.mkSimple (if s.platform then "UInt64" else s.bits.type))
  let kind := s.bits.constructor `LeanCodegen.Source.ScalarKind
  let unary := op.shape matches .unary
  let value ← if unary then `($(s.const op.name) $(← s.ofWord (← `(($ws).1))))
    else `($(s.const op.name) $(← s.ofWord (← `(($ws).1))) $(← s.ofWord (← `(($ws).2.1))))
  let word ← if s.platform then `($(mkCIdent ``USize.toUInt64) $(← s.toBits value))
    else s.toBits value
  let words ← if unary then `($bits × $(mkCIdent `Unit)) else `($bits × $bits × $(mkCIdent `Unit))
  let arguments : Array Term := if unary then #[kind] else #[kind, kind]
  let symbol := s!"lean_{s.symbol}_{op.symbol}"
  let doc := docComment s!"The row of `{s.type}.{op.name}`, the `lean.h` function `{symbol}`\
    {if s.platform then ", on 64-bit targets (`System.Platform.numBits = 64`)" else ""}."
  `(command| $doc:docComment def $(mkIdent (signedCompareRowName s op)) :
      $(mkCIdent `LeanCodegen.Source.Row) :=
      { name := $(quote (Name.str (.mkSimple s.type) op.name)), symbol := $(quote symbol),
        arguments := [$arguments,*], result := $kind,
        eval := fun ($ws : $words) => $(← s.result word) })

/-- `signed_bitwise_source_rows` declares the source rows `int8Land`, `int8Lor`, `int8Xor`,
`int8Complement`, …, `isizeComplement` of the bitwise operations of the signed types,
`int8ShiftLeft`, `int8ShiftRight`, …, `isizeShiftRight` of their shifts, `int8Abs` … `isizeAbs` of
`abs` and `int8Div`, `int8Mod`, …, `isizeMod` of `div` and `mod` (`signedBitwiseRows`), in the
current namespace (`Source.Rows`). -/
elab "signed_bitwise_source_rows" : command => do
  for (s, op) in signedBitwiseRows do
    elabCommand (← liftMacroM (signedBitwiseSourceRow s op))

/-- `signed_bitwise_rows%` is the list of the source rows of the bitwise operations of the signed
types, in the order of `signed_bitwise_source_rows`. -/
syntax "signed_bitwise_rows%" : term

macro_rules
  | `(signed_bitwise_rows%) => do
    let rows : Array Term := signedBitwiseRows.toArray.map fun (s, op) =>
      mkCIdent (`LeanCodegen.Source.Rows ++ signedCompareRowName s op)
    `([$rows,*])

/-- `signed_bitwise_definitions%` is the list of the entries of the lowering table of the bitwise
operations of the signed types, in the order of `signed_bitwise_source_rows`: the symbol, the C
names `signedRowNames` of the parameters and temporaries, and the body `signedBitwiseBody`
over a naming `ident` of these names. -/
syntax "signed_bitwise_definitions%" : term

macro_rules
  | `(signed_bitwise_definitions%) => do
    let ident := mkIdent `ident
    let entries ← signedBitwiseRows.toArray.mapM fun (s, op) => do
      let names := signedRowNames s op
      `($(mkCIdent `LeanCodegen.EmitC.UIntHeaderClight.Definition.mk)
          $(quote s!"lean_{s.symbol}_{op.symbol}") $(quote names)
          fun $ident => $(← signedBitwiseBody s op
            (← names.toArray.mapM fun c => `($ident $(quote c)))))
    `([$entries,*])

/-! ## `ISize` as the 64-bit word -/

/-- A row of `ISize` as the 64-bit word of the LP64 targets, whose `ptrdiff_t` is `long` and
whose `size_t` is `unsigned long` (`lean.h` lines 2506, 2647, 2787, 2929, 2962-2980 and
3070-3073): an operation `add`, `sub`, `mul` or `neg` of `signedOperations` at `ISize`
(`lean_isize_add` …), with the body of `Int64` on the `size_t` bits; the conversion
`lean_intN_to_isize` of a signed type of the table to `ISize`; or the conversion
`lean_isize_to_intN` of `ISize` to a signed type of the table, both with the body
`SignedHeaderClight.conversion` of the `Int64` conversions (`Signed.fixed`). -/
inductive WordRow where
  /-- `lean_isize_add`, `_sub`, `_mul` or `_neg` -/
  | operation (op : Operation)
  /-- `lean_intN_to_isize` -/
  | toISize (source : Signed)
  /-- `lean_isize_to_intN` -/
  | ofISize (target : Signed)

/-- The 12 rows of `ISize` as the 64-bit word, the one table of the family: `lean_isize_add`,
`_sub`, `_mul`, `_neg`, then `lean_int8_to_isize` … `lean_int64_to_isize`, then
`lean_isize_to_int8` … `lean_isize_to_int64`. -/
def wordRows : List WordRow :=
  signedOperations.map .operation ++ Signed.all.map .toISize ++ Signed.all.map .ofISize

namespace WordRow

/-- The signed type of the argument of the row (`ISize` for an operation and a conversion from
`ISize`). -/
def source : WordRow → Signed
  | .operation _ => .isize
  | .toISize s => s
  | .ofISize _ => .isize

/-- The signed type of the result of the row (`ISize` for an operation and a conversion to
`ISize`). -/
def target : WordRow → Signed
  | .operation _ => .isize
  | .toISize _ => .isize
  | .ofISize t => t

/-- The field of the Lean function of the row in the namespace of `source`: `add` (`ISize.add`),
`toISize` (`Int8.toISize`) or `toInt8` (`ISize.toInt8`). -/
def name : WordRow → String
  | .operation op => op.name
  | .toISize _ => "toISize"
  | .ofISize t => "to" ++ t.type

/-- The `lean.h` symbol of the row: `lean_isize_add`, `lean_int8_to_isize` or
`lean_isize_to_int8`. -/
def symbol : WordRow → String
  | .operation op => s!"lean_isize_{op.symbol}"
  | .toISize s => s!"lean_{s.symbol}_to_isize"
  | .ofISize t => s!"lean_isize_to_{t.symbol}"

/-- Whether the row is binary (`add`, `sub`, `mul`); the others have one argument. -/
def binary : WordRow → Bool
  | .operation op => (op.shape matches .binary)
  | _ => false

/-- The C names of the parameters of the row in `lean.h`: `a1` and `a2` for a binary operation,
`a` otherwise. -/
def names (row : WordRow) : List String :=
  if row.binary then ["a1", "a2"] else ["a"]

/-- The name of the source row: `isizeAdd`, `int8ToISize` or `isizeToInt8`. -/
def rowName (row : WordRow) : Name :=
  .mkSimple (row.source.symbol ++ row.name.capitalize)

/-- The Clight body of the row over the identifiers `names` of its parameters: the unsigned body
`UIntHeaderClight.add` (…, `neg`) at the width of the `Int64` bits for an operation, as for
`Int64` (`Signed.fixed`), and `SignedHeaderClight.conversion` at the Clight types of the `Int64`
words in place of those of `ISize` for a conversion. -/
def body (row : WordRow) (names : Array Term) : MacroM Term := do
  match row with
  | .operation op =>
    `($(mkCIdent (.str `LeanCodegen.EmitC.UIntHeaderClight op.name))
        $(Signed.isize.fixed.bits.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width) $names*)
  | _ =>
    let source := row.source.fixed
    let target := row.target.fixed
    `($(mkCIdent `LeanCodegen.EmitC.SignedHeaderClight.conversion) $(source.unsignedType)
        $(← source.signedType) $(← target.signedType)
        $(target.bits.constructor `LeanCodegen.EmitC.UIntHeaderClight.Width) $names*)

/-- The source row of the row: the extern (`ISize.add`, `Int8.toISize`, `ISize.toInt8`), the
symbol, the words of the bits of the arguments and of the result, and the kernel function, the
bits of the Lean function on the signed values of the words (`Signed.ofWord`); the bits of an
`ISize` result are the `size_t` word `r.toUSize.toUInt64`, and the result is there only when
`System.Platform.numBits = 64` (`Signed.result`). -/
def sourceRow (row : WordRow) : MacroM Command := do
  let ws := mkIdent `ws
  let source := row.source
  let target := row.target
  let bits := mkCIdent (.mkSimple (if source.platform then "UInt64" else source.bits.type))
  let kind (s : Signed) := s.bits.constructor `LeanCodegen.Source.ScalarKind
  let first ← source.ofWord (← `(($ws).1))
  let value ← if row.binary then
      `($(source.const row.name) $first $(← source.ofWord (← `(($ws).2.1))))
    else `($(source.const row.name) $first)
  let word ← if target.platform then `($(mkCIdent ``USize.toUInt64) $(← target.toBits value))
    else target.toBits value
  let words ← if row.binary then `($bits × $bits × $(mkCIdent `Unit))
    else `($bits × $(mkCIdent `Unit))
  let arguments : Array Term := if row.binary then #[kind source, kind source] else #[kind source]
  let doc := docComment s!"The row of `{source.type}.{row.name}`, the `lean.h` function \
    `{row.symbol}`, on 64-bit targets (`System.Platform.numBits = 64`)."
  `(command| $doc:docComment def $(mkIdent row.rowName) : $(mkCIdent `LeanCodegen.Source.Row) :=
      { name := $(quote (Name.str (.mkSimple source.type) row.name)), symbol := $(quote row.symbol),
        arguments := [$arguments,*], result := $(kind target),
        eval := fun ($ws : $words) => $(← Signed.isize.result word) })

end WordRow

/-- `isize_word_source_rows` declares the source rows `isizeAdd`, `isizeSub`, `isizeMul`,
`isizeNeg`, `int8ToISize` … `int64ToISize` and `isizeToInt8` … `isizeToInt64` of the rows of
`ISize` as the 64-bit word (`wordRows`), in the current namespace (`Source.Rows`). -/
elab "isize_word_source_rows" : command => do
  for row in wordRows do
    elabCommand (← liftMacroM row.sourceRow)

/-- `isize_word_rows%` is the list of the source rows of `ISize` as the 64-bit word, in the order
of `isize_word_source_rows`. -/
syntax "isize_word_rows%" : term

macro_rules
  | `(isize_word_rows%) => do
    let rows : Array Term := wordRows.toArray.map fun row =>
      mkCIdent (`LeanCodegen.Source.Rows ++ row.rowName)
    `([$rows,*])

/-- `isize_word_definitions%` is the list of the entries of the lowering table of the rows of
`ISize` as the 64-bit word, in the order of `isize_word_source_rows`: the symbol, the C names
`WordRow.names` of the parameters, and the body `WordRow.body` over a naming `ident` of these
names. -/
syntax "isize_word_definitions%" : term

macro_rules
  | `(isize_word_definitions%) => do
    let ident := mkIdent `ident
    let entries ← wordRows.toArray.mapM fun row => do
      `($(mkCIdent `LeanCodegen.EmitC.UIntHeaderClight.Definition.mk) $(quote row.symbol)
          $(quote row.names)
          fun $ident => $(← row.body (← row.names.toArray.mapM fun c => `($ident $(quote c)))))
    `([$entries,*])

end LeanCodegen.Tactic.Header.Generate
