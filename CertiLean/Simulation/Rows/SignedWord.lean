/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.Signed
public import CertiLean.Simulation.Rows.SignedBitwise
public import CertiLean.Simulation.Rows.SignedConversion

/-!
# `ISize` as the 64-bit word

`lean.h` passes an `ISize` as the `size_t` of its bits and defines its arithmetic and its
conversions on that word: `lean_isize_add`, `_sub`, `_mul` and `_neg` are `return a1 + a2;`,
`return a1 - a2;`, `return 1U * a1 * a2;` and `return -a;` on `size_t` (lines 3092-3110), the
bodies of `lean_int64_add` … `lean_int64_neg` on the LP64 targets, where `size_t` is
`unsigned long`; `lean_intN_to_isize` is `return (size_t)(ptrdiff_t)(intN_t)a;` (lines 2636, 2777,
2917, 3059) and `lean_isize_to_intN` is `return (uintN_t)(intN_t)(ptrdiff_t)a;` (lines 3200-3203),
the bodies `SignedHeaderClight.conversion` of the `Int64` conversions, `ptrdiff_t` being `long`.

`isize_word_header_theorems` declares, for each of the 12 rows of the one table
`Tactic.Header.Generate.wordRows`, the header theorem of its function with its attribute
`@[header_row]`: `ISize.computes_add`, `computes_sub`, `computes_mul`, `computes_neg`,
`Int8.computes_toISize` … `Int64.computes_toISize` and `ISize.computes_toInt8` …
`ISize.computes_toInt64` (in the namespaces `CertiLean.Tactic.Header.ISize`, `….Int8`, …), each
under the premise `System.Platform.numBits = 64`: on a 64-bit target the `size_t` word of an
`ISize` is the `uint64_t` of its `Int64` (`ISize.toUSize_toUInt64`), and `ISize.toInt64`
commutes with the four operations and the conversions (`toInt64_toISize`, and
`Int64.toISize_add` … of the core library), so each theorem is that of `Int64` at the
`toInt64` of the arguments: `ISize.computes_word_of_toInt64` and `Int64.computes_add` for the
operations, `Int8.computes_toInt64` and `Int64.computes_toInt8` (…) for the conversions, and
`header_signed_computes` for the two conversions between `Int64` and `ISize`, whose body
`(uint64_t)(int64_t)(ptrdiff_t)a` returns its argument.

The 12 bodies are entries of the lowering table `UIntHeaderClight.definitions`
(`isize_word_definitions%`) and the 12 rows are rows of `Source.Header.rowTable`
(`isize_word_source_rows`, `isize_word_rows%`), with the table bodies of
`Concrete.Runtime.Header.rowBodies` (`isize_word_row_bodies%`), all generated from `wordRows`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.ISize

/-- On 64-bit targets (`System.Platform.numBits = 64`), the `Int64` of the `ISize` of an `Int64`
is that `Int64` (the core library states `ISize.toISize_toInt64`, the other way round). -/
theorem toInt64_toISize (numBits : System.Platform.numBits = 64) (x : Int64) :
    x.toISize.toInt64 = x := by
  apply Int64.toBitVec_inj.mp
  simp only [ISize.toBitVec_toInt64, Int64.toBitVec_toISize]
  generalize x.toBitVec = y
  generalize System.Platform.numBits = n at numBits ⊢
  subst numBits
  simp [BitVec.signExtend_eq]

end CertiLean.Tactic.Header.ISize

namespace CertiLean.Tactic.Header.Generate
meta section

open Lean Elab Command

/-- The term `op a b` (or `op a` for `neg`) of the operation `name` (`add`, `sub`, `mul`, `neg`)
in the notation of the core lemmas `Int64.toISize_add` … `Int64.toISize_neg`. -/
def wordNotation (name : String) (a b : Term) : MacroM Term :=
  match name with
  | "add" => `($a + $b)
  | "sub" => `($a - $b)
  | "mul" => `($a * $b)
  | _ => `(-$a)

/-- The header theorem of the row `row` of `wordRows`, with its attribute `@[header_row]`, in the
namespace of the type of its argument (`CertiLean.Tactic.Header.ISize.computes_add`,
`….Int8.computes_toISize`, `….ISize.computes_toInt8`): the body `WordRow.body`, on the bits of the
arguments, returns the bits of the Lean function, when `System.Platform.numBits = 64`. An
operation is the theorem of `Int64` at the `toInt64` of the arguments
(`ISize.computes_word_of_toInt64`, with `toInt64_toISize` and the core lemma `Int64.toISize_add`
(…) of the operation); a conversion to `ISize` is that of the conversion to `Int64`
(`Int8.toInt64_toISize`, …, `toInt64_toISize` at `Int64`), and a conversion from `ISize` that of
the conversion from `Int64` at `a.toInt64` (`ISize.toInt8_toInt64`, …); at `Int64`, whose
conversion to itself has no theorem, `header_signed_computes`. -/
def wordTheorem (row : WordRow) : MacroM Command := do
  let first := mkIdent `first
  let second := mkIdent `second
  let distinct := mkIdent `distinct
  let numBits := mkIdent `numBits
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let source := row.source
  let target := row.target
  let header := `CertiLean.Tactic.Header
  let int64 (field : String) := mkCIdent (header ++ `Int64 ++ .mkSimple field)
  let usizeWord := mkCIdent (header ++ `ISize ++ `toUSize_toUInt64)
  let toInt64ToISize := mkCIdent (header ++ `ISize ++ `toInt64_toISize)
  let transfer := mkCIdent (header ++ `ISize ++ `computes_word_of_toInt64)
  let function := source.const row.name
  let toInt64 (x : Term) : MacroM Term := `($(mkCIdent ``ISize.toInt64) $x)
  let statement ← if row.binary then
      `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $(mkIdent `program)
          $(mkIdent `runtime) $(← row.body #[first, second])
          [$(← source.value a), $(← source.value b)] $(← target.value (← `($function $a $b))))
    else
      `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $(mkIdent `program)
          $(mkIdent `runtime) $(← row.body #[first]) [$(← source.value a)]
          $(← target.value (← `($function $a))))
  let proof ← match row with
    | .operation op =>
      let operation ← wordNotation op.name a b
      let words ← wordNotation op.name (← toInt64 a) (← toInt64 b)
      let equation ← `(by rw [← $toInt64ToISize:ident $numBits ($words)]; simp)
      let typed ← `(($equation : $(← toInt64 (← `(($operation)))) = $words))
      if row.binary then
        `($transfer $numBits (args := [$a, $b]) $typed
            ($(int64 ("computes_" ++ op.name)) $distinct $(← toInt64 a) $(← toInt64 b)))
      else
        `($transfer $numBits (args := [$a]) $typed
            ($(int64 ("computes_" ++ op.name)) $(← toInt64 a)))
    | .toISize s =>
      if s == .int64 then
        `(by rw [$usizeWord:ident $numBits, $toInt64ToISize:ident $numBits]; header_signed_computes)
      else
        `(by
            rw [$usizeWord:ident $numBits,
              $(mkCIdent (.str (.mkSimple s.type) "toInt64_toISize")):ident]
            exact $(mkCIdent (header ++ .mkSimple s.type ++ `computes_toInt64)) $a)
    | .ofISize t =>
      if t == .int64 then
        `(by rw [$usizeWord:ident $numBits $a]; header_signed_computes)
      else
        `(by
            rw [$usizeWord:ident $numBits $a,
              ← $(mkCIdent (.str `ISize ("to" ++ t.type ++ "_toInt64"))):ident]
            exact $(int64 ("computes_to" ++ t.type)) $(← toInt64 a))
  let type := mkCIdent (.mkSimple source.type)
  let premise ← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64))
  let binders ← if row.binary then do
      pure ((← modelBinders) ++ #[← `(bracketedBinder| {$first $second : $ident}), premise,
        ← `(bracketedBinder| ($distinct : $first ≠ $second)),
        ← `(bracketedBinder| ($a $b : $type))])
    else do
      pure ((← modelBinders) ++ #[← `(bracketedBinder| {$first : $ident}), premise,
        ← `(bracketedBinder| ($a : $type))])
  let attr : TSyntax `attr := ⟨mkNode `CertiLean.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (.str (.mkSimple source.type) row.name),
      Syntax.mkStrLit row.symbol]⟩
  let arguments := if row.binary then "`a` and `b`" else "`a`"
  let call :=
    if row.binary then s!"{source.type}.{row.name} a b" else s!"{source.type}.{row.name} a"
  let doc := docComment s!"`{row.symbol}` on the bits of {arguments} returns the bits of \
    `{call}`, when `System.Platform.numBits = 64`."
  `(command| $doc:docComment @[$attr:attr]
      theorem $(mkIdent (header ++ .mkSimple source.type ++ .mkSimple ("computes_" ++ row.name)))
        $binders* : $statement := $proof)

/-- `isize_word_header_theorems` declares the 12 header theorems of the rows of `ISize` as the
64-bit word (`wordRows`), each with its attribute `@[header_row]`, in the namespaces
`CertiLean.Tactic.Header.ISize` (the operations and the conversions from `ISize`) and
`CertiLean.Tactic.Header.Int8` … `Int64` (the conversions to `ISize`). -/
elab "isize_word_header_theorems" : command => do
  for row in wordRows do
    elabCommand (← liftMacroM (wordTheorem row))

end
end CertiLean.Tactic.Header.Generate

isize_word_header_theorems
