/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Generate.Float
public meta import Lean

public import CertiLean.Contract.Rows.Generate.Float
public import CertiLean.Simulation.Rows.Basic

/-!
# The conversions to `float`, generated from the words

`lean.h` converts each unsigned word and the bits of each signed type to a `float`
(`lean_uint8_to_float32` … `lean_usize_to_float32`, `lean_int8_to_float32` …
`lean_int64_to_float32`). `float32_conversion_header_theorems` declares, for each of these nine
functions, in the order of `widths` and `Signed.all`:

* the `Binary32` lemma `CompCert.V318.Concrete.Binary32.ofWord32_unsigned_uint8` (…), with the
  name of the `Binary64` lemma of the width (`Word.toFloatLemma`, `Signed.toFloatLemma`):
  `FloatFormat.ofWord .unsigned` of the 32- or 64-bit word of `a`, or `FloatFormat.ofWord .signed`
  of the sign extension of the bits of `a`, is `Float32.toBits (UInt8.toFloat32 a)`
  (…), for every `a`;
* the header row `Tactic.Header.UInt8.computes_toFloat32` … `Tactic.Header.Int64.computes_toFloat32`
  with its attribute `@[header_row UInt8.toFloat32 "lean_uint8_to_float32"]` (…): the Clight body
  `Float32HeaderClight.ofUInt8` (…; at `size_t` the body `ofUInt64` of the width of the bodies,
  `Word.bodyWord`) on the value of the word `a`, or of the bits of `a`, returns the `float` of the
  bits `Float32.toBits (UInt8.toFloat32 a)` (…), for every `a`. The proof rewrites by the lemma and
  runs `header_computes` on the body.

It then declares the row `Tactic.Header.ISize.computes_toFloat32` of `lean_isize_to_float32`,
under the premise `System.Platform.numBits = 64`, the row of `Int64` at `a.toInt64` on the LP64
`size_t` word of `a` (`isizeConversionTheorem` of `Contract.Rows.Generate.Float`).

The module imports `Contract.Rows.Generate.Float` and `Simulation.Rows.Basic`, whose tactic
`header_computes` the generated proofs run: the generated declarations name their other constants
by their full names, which the modules that run the command import (`CertiLean.Contract.Rows.LeanFloat32`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

/-- The name of the `Binary32` lemma of the conversion `lemma` of `Binary64` (`Word.toFloatLemma`,
`Signed.toFloatLemma`): the lemma of the same name in `CompCert.V318.Concrete.Binary32`. -/
def binary32Lemma (lemma : Ident) : Name :=
  .str `CertiLean.CompCert.V318.Concrete.Binary32 lemma.getId.eraseMacroScopes.getString!

/-- The 32- or 64-bit word of `x` of type `w.type` that a Clight body receives
(`Word.value`): its `UInt32` up to 32 bits, its `UInt64` at 64 bits. -/
def Word.word (w : Word) (x : Term) : MacroM Term :=
  match w.kind with
  | "uint32" | "uint64" => pure x
  | "usize" => `($(usize.const "toUInt64") $x)
  | _ => `($(w.const "toUInt32") $x)

/-- The statement of the `Binary32` lemma of the conversion of `x` of type `type` to `float`:
`FloatFormat.ofWord signedness` of `word` (a `UInt32`, or a `UInt64` at 64 bits) is the bits of
`T.toFloat32 x`. -/
def float32LinkStatement (type : String) (signedness : String) (word x : Term) :
    MacroM Term := do
  let convert := mkCIdent `CertiLean.CompCert.V318.Concrete.FloatFormat.ofWord
  let sign := mkCIdent (.str `CertiLean.CompCert.V318.Clight.Signedness signedness)
  `($convert $sign $word = $(mkCIdent `Float32.toBits) ($(mkCIdent (.str (.mkSimple type)
    "toFloat32")) $x))

/-- The `Binary32` lemma `name` of the type `type` with the docstring `text`, the statement and
the proof. -/
def float32LinkCommand (name : Name) (type text : String) (statement proof : Term) :
    MacroM Command := do
  let a := mkIdent `a
  `(command| $(docComment text):docComment
      theorem $(mkIdent name) ($a : $(mkCIdent (.mkSimple type))) : $statement := $proof)

/-- The `Binary32` lemma of the unsigned word `w`: `rfl` at `uint32_t` and `uint64_t`; below 32
bits and at `size_t` the value of the word is that of `a` (`UInt8.toNat_toUInt32`, …,
`USize.toNat_toUInt64`). -/
def Word.float32Link (w : Word) : MacroM Command := do
  let a := mkIdent `a
  let ofNat := mkCIdent `Float32.Model.ofNat
  let proof ← match w.kind with
    | "uint32" | "uint64" => `(rfl)
    | kind => do
      let wide := if kind == "usize" then "UInt64" else "UInt32"
      let lemma := mkCIdent (.str (.mkSimple w.type) s!"toNat_to{wide}")
      `(by
        show ($ofNat ($(mkCIdent (.str (.mkSimple wide) "toNat")) $(← w.word a))).toBits =
          ($ofNat ($(w.const "toNat") $a)).toBits
        rw [$lemma:ident])
  let text := if w == .usize then
      "`FloatFormat.ofWord .unsigned` of the LP64 `size_t` of `a` is the bits of \
        `USize.toFloat32 a`."
    else if w.bits < 32 then
      s!"`FloatFormat.ofWord .unsigned` of the zero extension of `a` is the bits of \
        `{w.type}.toFloat32 a`."
    else
      s!"`FloatFormat.ofWord .unsigned a` is the bits of `{w.type}.toFloat32 a`."
  float32LinkCommand (binary32Lemma w.toFloatLemma) w.type text
    (← float32LinkStatement w.type "unsigned" (← w.word a) a) proof

/-- The `Binary32` lemma of the signed type `s`: `rfl` at `Int32` and `Int64`; at `Int8` and
`Int16` the sign extension of the bits reads as `Int8.toInt a` (`Binary64.signed_cast_i8`,
`Binary64.signed_cast_i16`). -/
def Signed.float32Link (s : Signed) : MacroM Command := do
  let a := mkIdent `a
  let bits ← s.bits.word (← s.toBits a)
  let (word, proof) ← match s.bits.bits with
    | 8 | 16 => do
      let size := mkCIdent (.str `CertiLean.CompCert.V318.Clight.IntSize s!"i{s.bits.bits}")
      let signed := mkCIdent `CertiLean.CompCert.V318.Clight.Signedness.signed
      let lemma := mkCIdent (.str `CertiLean.CompCert.V318.Concrete.Binary64
        s!"signed_cast_i{s.bits.bits}")
      let ofInt := mkCIdent `Float32.Model.ofInt
      pure (← `($(mkCIdent `CertiLean.CompCert.V318.Concrete.Word32.cast) $size $signed $bits),
        ← `(by
          show ($ofInt _).toBits = ($ofInt ($(s.const "toInt") $a)).toBits
          rw [$lemma:ident]))
    | _ => pure (bits, ← `(by rfl))
  let text := if s.bits.bits < 32 then
      s!"`FloatFormat.ofWord .signed` of the sign extension of the bits of `a` is the bits of \
        `{s.type}.toFloat32 a`."
    else
      s!"`FloatFormat.ofWord .signed` of the bits of `a` is the bits of \
        `{s.type}.toFloat32 a`."
  float32LinkCommand (binary32Lemma s.toFloatLemma) s.type text
    (← float32LinkStatement s.type "signed" word a) proof

/-- The header row `T.computes_toFloat32` of the conversion of the Lean type `type` (`UInt8` or
`Int8`, …) to `float`: the Clight body `Float32HeaderClight.ofUInt8` (…, the body of the type
`bodyType`) on `argument`, the value of `a`, returns the `float` of the bits of `T.toFloat32 a`;
the proof rewrites by `lemma` and runs `header_computes` with the definitions `bodies` of the
body. -/
def float32ConversionTheorem (type bodyType symbol text : String) (lemma : Ident)
    (bodies : Array Ident) (argument : Ident → MacroM Term) : MacroM Command := do
  let a := mkIdent `a
  let first := mkIdent `first
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let function := mkCIdent (.str (.mkSimple type) "toFloat32")
  let body := mkCIdent (.str `CertiLean.EmitC.Float32HeaderClight ("of" ++ bodyType))
  let binders := (← modelBinders) ++ #[← `(bracketedBinder| {$first : $ident}),
    ← `(bracketedBinder| ($a : $(mkCIdent (.mkSimple type))))]
  let statement ← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $(mkIdent `program)
    $(mkIdent `runtime) ($body $first) [$(← argument a)]
    ($(mkCIdent `CertiLean.CompCert.V318.Concrete.Value.single)
      ($(mkCIdent `Float32.toBits) ($function $a))))
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    (#[body] ++ bodies).mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
  let proof ← `(by
    rw [← $lemma:ident]
    header_computes [$lemmas,*])
  let attr : TSyntax `attr := ⟨mkNode `CertiLean.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (.str (.mkSimple type) "toFloat32"),
      Syntax.mkStrLit s!"lean_{symbol}_to_float32"]⟩
  let name := mkIdent (.str (.str `CertiLean.Tactic.Header type) "computes_toFloat32")
  `(command| $(docComment text):docComment @[$attr:attr]
      theorem $name $binders* : $statement := $proof)

/-- `float32_conversion_header_theorems` declares the nine `Binary32` lemmas and the nine header
rows `Tactic.Header.UInt8.computes_toFloat32` … `Tactic.Header.USize.computes_toFloat32` and
`Tactic.Header.Int8.computes_toFloat32` … `Tactic.Header.Int64.computes_toFloat32`, each lemma
before its row, then the row `Tactic.Header.ISize.computes_toFloat32` (`isizeConversionTheorem`),
each row with its attribute `@[header_row]`. -/
elab "float32_conversion_header_theorems" : command => do
  let unary := mkCIdent `CertiLean.EmitC.UIntHeaderClight.unaryFunction
  let conversion := mkCIdent `CertiLean.EmitC.FloatHeaderClight.conversion
  let signed := mkCIdent `CertiLean.EmitC.Float32HeaderClight.signedConversion
  for w in widths do
    elabCommand (← liftMacroM w.float32Link)
    let text := if w == .usize then
        s!"`lean_{w.symbol}_to_float32` on the LP64 `size_t` `a` returns the bits of \
          `{w.type}.toFloat32 a`."
      else s!"`lean_{w.symbol}_to_float32` on `a` returns the bits of `{w.type}.toFloat32 a`."
    elabCommand (← liftMacroM (float32ConversionTheorem w.type w.bodyWord.type w.symbol text
      (mkCIdent (binary32Lemma w.toFloatLemma)) #[conversion, unary] (fun a => w.value a)))
  for s in Signed.all do
    elabCommand (← liftMacroM s.float32Link)
    elabCommand (← liftMacroM (float32ConversionTheorem s.type s.type s.symbol
      s!"`lean_{s.symbol}_to_float32` on the bits of `a` returns the bits of \
        `{s.type}.toFloat32 a`."
      (mkCIdent (binary32Lemma s.toFloatLemma)) #[signed, unary] (fun a => s.value a)))
  elabCommand (← liftMacroM (isizeConversionTheorem true))

end CertiLean.Tactic.Header.Generate
