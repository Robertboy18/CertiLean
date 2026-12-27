/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Rows.Generate.Signed

/-!
# The conversions to `double`, generated from the words

`lean.h` converts each unsigned word and the bits of each signed type to a `double`
(`lean_uint8_to_float` … `lean_usize_to_float`, `lean_int8_to_float` … `lean_int64_to_float`).
`float_conversion_header_theorems` declares the nine header rows
`Tactic.Header.UInt8.computes_toFloat` … `Tactic.Header.USize.computes_toFloat` and
`Tactic.Header.Int8.computes_toFloat` … `Tactic.Header.Int64.computes_toFloat`, each with its
attribute `@[header_row UInt8.toFloat "lean_uint8_to_float"]`: the Clight body
`FloatHeaderClight.ofUInt8` (…) on the value of the word, or of the bits of the signed word,
returns the bits of `UInt8.toFloat a` (…). Each is the theorem
`Tactic.Header.Float.computes_ofUInt8` (…) of the body rewritten by the `Binary64` lemma of the
width (`Binary64.ofWord32_unsigned_uint8` …), as in `Tactic.Header.LeanFloat`. The command then
declares the row `Tactic.Header.ISize.computes_toFloat` of `lean_isize_to_float`, under the
premise `System.Platform.numBits = 64` (`isizeConversionTheorem`, which also gives the row
`Tactic.Header.ISize.computes_toFloat32` of `lean_isize_to_float32`): on the LP64 targets the
body of `ISize` is that of `Int64` on the `size_t` word of `a`, and the row is that of `Int64` at
`a.toInt64`.

The module imports only `CertiLean.Runtime.Rows.Generate.Signed` (and so `Lean`): the generated
declarations name their constants by their full names, which the modules that run the command
import.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

/-- The `Binary64` lemma `ofWord32_unsigned_uint8` (at `uint8_t`) stating that the conversion of
the value of the word `w` to `double` is the bits of `toFloat`. -/
def Word.toFloatLemma (w : Word) : Ident :=
  let size := if w.bits == 64 then "64" else "32"
  let suffix := if w.kind == "uint32" || w.kind == "uint64" then "" else "_" ++ w.kind
  mkCIdent (.str `CertiLean.CompCert.V318.Concrete.Binary64 s!"ofWord{size}_unsigned{suffix}")

/-- The `Binary64` lemma `ofWord32_signed_int8` (at `int8_t`) stating that the conversion of the
signed value of the bits of `s` to `double` is the bits of `toFloat`. -/
def Signed.toFloatLemma (s : Signed) : Ident :=
  let size := if s.bits.bits == 64 then "64" else "32"
  mkCIdent (.str `CertiLean.CompCert.V318.Concrete.Binary64 s!"ofWord{size}_signed_{s.symbol}")

/-- The header row `T.computes_toFloat` of the conversion of the Lean type `type` (`UInt8` or
`Int8`, …) to `double`: the Clight body `FloatHeaderClight.ofUInt8` (…) on `argument`, the value
of `a`, returns the bits of `T.toFloat a`; the proof rewrites by `lemma` and applies the theorem
`Tactic.Header.Float.computes_ofUInt8` (…) of the body to `bits`, the word of `a`. -/
def floatConversionTheorem (type symbol text : String) (lemma : Ident)
    (argument : Ident → MacroM Term) (bits : Ident → MacroM Term) : MacroM Command := do
  let a := mkIdent `a
  let first := mkIdent `first
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let typeIdent := mkCIdent (.mkSimple type)
  let function := mkCIdent (.str (.mkSimple type) "toFloat")
  let body := mkCIdent (.str `CertiLean.EmitC.FloatHeaderClight ("of" ++ type))
  let generic := mkCIdent (.str `CertiLean.Tactic.Header.Float ("computes_of" ++ type))
  let binders := (← modelBinders) ++ #[← `(bracketedBinder| {$first : $ident}),
    ← `(bracketedBinder| ($a : $typeIdent))]
  let statement ← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $(mkIdent `program)
    $(mkIdent `runtime) ($body $first) [$(← argument a)]
    ($(mkCIdent `CertiLean.CompCert.V318.Concrete.Value.float)
      ($(mkCIdent `Float.toBits) ($function $a))))
  let proof ← `(by
    rw [← $lemma:ident]
    exact $generic $(← bits a))
  let attr : TSyntax `attr := ⟨mkNode `CertiLean.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (.str (.mkSimple type) "toFloat"),
      Syntax.mkStrLit s!"lean_{symbol}_to_float"]⟩
  let name := mkIdent (.str (.str `CertiLean.Tactic.Header type) "computes_toFloat")
  `(command| $(docComment text):docComment @[$attr:attr]
      theorem $name $binders* : $statement := $proof)

/-- The header row `Tactic.Header.ISize.computes_toFloat` of `lean_isize_to_float` (when not
`float32`) or `Tactic.Header.ISize.computes_toFloat32` of `lean_isize_to_float32` (when
`float32`), with its attribute `@[header_row]`: under the premise `System.Platform.numBits = 64`,
the body `FloatHeaderClight.ofInt64` (`Float32HeaderClight.ofInt64`) of `lean_int64_to_float`
(`lean_int64_to_float32`) on the `size_t` word of `a` returns the bits of `ISize.toFloat a`
(`ISize.toFloat32 a`). On the LP64 targets `size_t` is the `unsigned long` of `uint64_t` and
`ptrdiff_t` the `long` of `int64_t`, so `(double)(ptrdiff_t) a` is that body. The proof rewrites
the word by `ISize.toUSize_toUInt64` (the premise) and the conversion by `ISize.toInt_toInt64`
(both conversions read the integer `ISize.toInt a`, on every target), and applies the row of
`Int64` at `a.toInt64`. -/
def isizeConversionTheorem (float32 : Bool) : MacroM Command := do
  let a := mkIdent `a
  let first := mkIdent `first
  let numBits := mkIdent `numBits
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let header := `CertiLean.Tactic.Header
  let (target, value, space, symbol) := if float32 then
      ("Float32", "single", `CertiLean.EmitC.Float32HeaderClight, "lean_isize_to_float32")
    else ("Float", "float", `CertiLean.EmitC.FloatHeaderClight, "lean_isize_to_float")
  let field := "to" ++ target
  let function := mkCIdent (.str `ISize field)
  let model (name : String) := mkCIdent (.str (.str (.mkSimple target) "Model") name)
  let unpacked (name : String) := mkCIdent (.str `Float.Model.UnpackedFloat name)
  let toInt64 ← `($(mkCIdent ``ISize.toInt64) $a)
  let statement ← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $(mkIdent `program)
    $(mkIdent `runtime) ($(mkCIdent (.str space "ofInt64")) $first) [$(← Signed.isize.value a)]
    ($(mkCIdent (.str `CertiLean.CompCert.V318.Concrete.Value value))
      ($(mkCIdent (.str (.mkSimple target) "toBits")) ($function $a))))
  let proof ← `(by
    rw [$(mkCIdent (header ++ `ISize ++ `toUSize_toUInt64)):ident $numBits $a,
      show $function $a = $(mkCIdent (.str `Int64 field)) $toInt64 by
        simp only [$function:ident, $(mkCIdent (.str `Int64 field)):ident,
          $(model "ofISize"):ident, $(model "ofInt64"):ident, $(unpacked "ofISize"):ident,
          $(unpacked "ofInt64"):ident, $(mkCIdent ``ISize.toInt_toInt64):ident]]
    exact $(mkCIdent (header ++ `Int64 ++ .mkSimple ("computes_" ++ field))) $toInt64)
  let binders := (← modelBinders) ++ #[← `(bracketedBinder| {$first : $ident}),
    ← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64)),
    ← `(bracketedBinder| ($a : $(mkCIdent `ISize)))]
  let attr : TSyntax `attr := ⟨mkNode `CertiLean.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (.str `ISize field), Syntax.mkStrLit symbol]⟩
  let text := s!"`{symbol}` on the LP64 `size_t` of `a` returns the bits of `ISize.{field} a`, \
    when `System.Platform.numBits = 64`."
  `(command| $(docComment text):docComment @[$attr:attr]
      theorem $(mkIdent (header ++ `ISize ++ .mkSimple ("computes_" ++ field))) $binders* :
        $statement := $proof)

/-- `float_conversion_header_theorems` declares the header rows
`Tactic.Header.UInt8.computes_toFloat` … `Tactic.Header.USize.computes_toFloat` and
`Tactic.Header.Int8.computes_toFloat` … `Tactic.Header.Int64.computes_toFloat` and
`Tactic.Header.ISize.computes_toFloat` (`isizeConversionTheorem`), in this order, each with its
attribute `@[header_row]`. -/
elab "float_conversion_header_theorems" : command => do
  for w in widths do
    let text := if w == .usize then
        s!"`lean_{w.symbol}_to_float` on the LP64 `size_t` `a` returns the bits of \
          `{w.type}.toFloat a`."
      else s!"`lean_{w.symbol}_to_float` on `a` returns the bits of `{w.type}.toFloat a`."
    elabCommand (← liftMacroM (floatConversionTheorem w.type w.symbol text w.toFloatLemma
      (fun a => w.value a) (fun a => pure a)))
  for s in Signed.all do
    elabCommand (← liftMacroM (floatConversionTheorem s.type s.symbol
      s!"`lean_{s.symbol}_to_float` on the bits of `a` returns the bits of `{s.type}.toFloat a`."
      s.toFloatLemma (fun a => s.value a) (fun a => s.toBits a)))
  elabCommand (← liftMacroM (isizeConversionTheorem false))

end CertiLean.Tactic.Header.Generate
