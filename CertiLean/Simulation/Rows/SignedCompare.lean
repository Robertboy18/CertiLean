/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.UInt8

/-!
# The comparisons of the signed integer types of `lean.h`

`lean.h` defines `lean_intN_dec_eq`, `lean_intN_dec_lt` and `lean_intN_dec_le` at `N` = 8, 16,
32 and 64 as `intN_t lhs = (intN_t)a1; intN_t rhs = (intN_t)a2; return lhs op rhs;` on the bits
`a1` and `a2` of the arguments (`SignedHeaderClight.compare` of
`Runtime.Header.Inline.SignedCompare`). For each of the twelve, `IntN.computes_decEq`
(`computes_decLt`, `computes_decLe`) states that this body, run by the concrete model
`Concrete.clightModel program runtime` on the values of the bits of `a b : IntN`, returns the
`uint8_t` of `@decide (a = b) (IntN.decEq a b)` (of `IntN.decLt a b`, `IntN.decLe a b`), for all
`a` and `b`, all distinct parameter identifiers and all distinct temporaries. These are the
functions that `lean.h` gives the `@[extern]` declarations `Int8.decEq`, ..., `Int64.decLe` of
`Init.Data.SInt.Basic`. In CompCert the casts to `signed char` and `short` are the sign extensions
`Word32.cast .i8 .signed` and `Word32.cast .i16 .signed`, the casts to `int` and `long` keep the
word, and the comparisons are the signed comparisons `FixedWord.signedLess` at both widths (and
`signedLessEqual`) or the equality of the words: on the sign extensions of the bits these are the
order of `IntN.toInt` and the equality of `IntN` (`BitVec.toInt_signExtend_of_le`,
`BitVec.signExtend_inj`).

`header_signed_compare [h₁, …]` proves each theorem, and `signed_compare_header_theorems Int8`
(and at `Int16`, `Int32`, `Int64`, `ISize`) generates the three theorems of a type with their
attributes `@[header_row]`, one command per type for the three comparisons of the table of
`Tactic.Header.Generate` (`decEq`, `decLt`, `decLe`).

The comparisons of `ISize`, `lean_isize_dec_eq`, `_dec_lt` and `_dec_le` (`lean.h` lines
3178-3197), have the body of `lean_int64_dec_*`: `ptrdiff_t` is `long` and `size_t` is
`unsigned long` on the LP64 targets. `lean.h` passes an `ISize` as the `size_t` of its bits,
`.long a.toUSize.toUInt64`. On 64-bit targets (`System.Platform.numBits = 64`) this word is the
`uint64_t` of `a.toInt64` (`ISize.toUSize_toUInt64`), and `ISize.toInt64` preserves equality and
the order (`ISize.toInt64_inj`, `ISize.toInt64_lt`, `ISize.toInt64_le`), so `ISize.computes_decEq`
(`computes_decLt`, `computes_decLe`) is the theorem of `Int64` at `a.toInt64` and `b.toInt64`
(`ISize.computes_of_toInt64`), under the premise `System.Platform.numBits = 64`. They are a family
of rows for 64-bit targets only: their source rows have no result unless
`System.Platform.numBits = 64`, and on a 32-bit target the `size_t` word of a negative `ISize` is
not the `uint64_t` of its `Int64`.

The 15 bodies are entries of the lowering table `UIntHeaderClight.definitions` and the 15 rows
are rows of `Source.Header.rowTable` (`Tactic.Header.Generate.Signed.signed_compare_source_rows`),
so `lake exe certify` relates a call of `lean_intN_dec_*` or `lean_isize_dec_*` to its row.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

/-- The sign extension from `w` bits to `v ≥ w` bits is injective. -/
theorem _root_.BitVec.signExtend_inj {w v : Nat} {x y : BitVec w} (h : w ≤ v) :
    x.signExtend v = y.signExtend v ↔ x = y :=
  ⟨fun e => by simpa [BitVec.setWidth_signExtend_of_le _ h] using congrArg (·.setWidth w) e,
    fun e => e ▸ rfl⟩

/-- Prove `Computes program runtime (SignedHeaderClight.compare ..) [a, b] v` for a comparison of a
signed integer type: the side conditions as `header_computes` proves them, with the distinctness
hypotheses `extra` of the parameters and the temporaries; then the body runs to the comparison of
the sign extensions of the bits, which the order lemmas of `IntN.toInt` and the injectivity of the
sign extension and of `IntN.toBitVec` turn into the decision of the Lean relation, and the two
results agree in both cases of the relation. Its `simp` calls rewrite with `Option.bind_some`
by the step `bindSome`, and its `simp_all` with `UIntType.false_toUInt8_toUInt32` (as
`UIntType.computes_decLt`). -/
macro "header_signed_compare" " [" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine CertiLean.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, -Option.bind_some, CertiLean.Tactic.Header.bindSome,
        CertiLean.EmitC.SignedHeaderClight.compare, $extra,*])
      (CertiLean.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [CertiLean.Runtime.Header.Inline.ParametersCasted, header_simp,
        CertiLean.EmitC.SignedHeaderClight.compare]
      and_intros <;> first
        | trivial
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
    · intro _ _
      simp [header_simp, -Option.bind_some, CertiLean.Tactic.Header.bindSome,
        CertiLean.EmitC.SignedHeaderClight.compare,
        CertiLean.EmitC.SignedHeaderClight.lift, CertiLean.EmitC.ScalarClight.signedIntType,
        $extra,*,
        CertiLean.CompCert.V318.Concrete.FixedWord.signedLess,
        CertiLean.CompCert.V318.Concrete.FixedWord.signedLessEqual,
        CertiLean.CompCert.V318.Concrete.FixedWord.signedLess,
        CertiLean.CompCert.V318.Concrete.FixedWord.signedLessEqual,
        CertiLean.CompCert.V318.Concrete.FixedWidth.signedLess,
        CertiLean.CompCert.V318.Concrete.FixedWidth.signedLessEqual,
        CertiLean.CompCert.V318.Concrete.FixedWidth.signExtend,
        CertiLean.CompCert.V318.Concrete.Word32.cast,
        CertiLean.CompCert.V318.Concrete.FixedWord.toBits,
        CertiLean.CompCert.V318.Concrete.FixedWord.ofBits,
          CertiLean.CompCert.V318.Concrete.Word32.ofBits,
        BitVec.slt_eq_decide, BitVec.sle_eq_decide, BitVec.toInt_signExtend_of_le,
        BitVec.setWidth_signExtend_of_le, BitVec.signExtend_inj,
        Int8.lt_iff_toInt_lt, Int16.lt_iff_toInt_lt, Int32.lt_iff_toInt_lt, Int64.lt_iff_toInt_lt,
        Int8.le_iff_toInt_le, Int16.le_iff_toInt_le, Int32.le_iff_toInt_le, Int64.le_iff_toInt_le,
        Int8.toBitVec_inj, Int16.toBitVec_inj, Int32.toBitVec_inj, Int64.toBitVec_inj]
      split <;> rename_i h <;> split at h <;>
        simp_all [-Int.not_le, -Int.not_lt,
          CertiLean.Tactic.Header.UIntType.false_toUInt8_toUInt32] <;>
        subst_vars <;> rfl))

end CertiLean.Tactic.Header

namespace CertiLean.Tactic.Header.ISize

open CertiLean.CompCert.V318
open CertiLean.Runtime.Header.Inline

/-- `ISize.toInt64` is injective. -/
theorem _root_.ISize.toInt64_inj {a b : _root_.ISize} : a.toInt64 = b.toInt64 ↔ a = b :=
  ⟨fun h => ISize.toInt_inj.mp (by rw [← ISize.toInt_toInt64, h, ISize.toInt_toInt64]),
    fun h => h ▸ rfl⟩

/-- On 64-bit targets (`System.Platform.numBits = 64`), the `size_t` word of an `ISize`, the
`UInt64` of its `USize`, is the `uint64_t` of its `Int64` (on a 32-bit target the first is the
zero extension of the bits and the second their sign extension). -/
theorem toUSize_toUInt64 (numBits : System.Platform.numBits = 64) (a : _root_.ISize) :
    a.toUSize.toUInt64 = a.toInt64.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp only [USize.toBitVec_toUInt64, ISize.toBitVec_toUSize, Int64.toBitVec_toUInt64,
    ISize.toBitVec_toInt64]
  generalize a.toBitVec = x
  revert x
  generalize System.Platform.numBits = n at numBits ⊢
  subst numBits
  intro x
  simp [BitVec.signExtend_eq, BitVec.setWidth_eq]

/-- On 64-bit targets (`System.Platform.numBits = 64`), a body that returns the `uint8_t` of the
decision of `p` from the `uint64_t` words of `a.toInt64` and `b.toInt64` returns that of `q` from
the `size_t` words of `a` and `b`, when `p ↔ q` (`toUSize_toUInt64`). -/
theorem computes_of_toInt64 (numBits : System.Platform.numBits = 64)
    {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {a b : _root_.ISize} {p q : Prop} [Decidable p] [Decidable q]
    (iff : p ↔ q)
    (computes : Computes program runtime function
      [.long a.toInt64.toUInt64, .long b.toInt64.toUInt64]
      (.int (Bool.toUInt8 (decide p)).toUInt32)) :
    Computes program runtime function [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.int (Bool.toUInt8 (decide q)).toUInt32) := by
  rwa [toUSize_toUInt64 numBits a, toUSize_toUInt64 numBits b, ← decide_eq_decide.mpr iff]

end CertiLean.Tactic.Header.ISize

namespace CertiLean.Tactic.Header.Generate
meta section

open Lean Elab Command

/-- The suffix of the lemma of a conversion of signed types that preserves the relation
`relation`: `inj` for `=` (`ISize.toInt64_inj`), `lt` for `<` and `le` for `≤`. -/
def relationLemma (relation : String) : String :=
  match relation with | "=" => "inj" | "<" => "lt" | _ => "le"

/-- The theorem `computes_name` of the comparison `op` of the relation `relation` at the signed
type `s`: the Clight body `SignedHeaderClight.compare` at the Clight type of the signed word, on
the bits of `a` and `b`, returns the `uint8_t` of the decision `s.name a b` of the relation, by
`header_signed_compare`. At a type of 64-bit targets (`ISize`) the theorem assumes
`System.Platform.numBits = 64` and is the theorem of the type `s.fixed` (`Int64`) at the
conversions `a.toInt64` and `b.toInt64`, by `ISize.computes_of_toInt64` and the lemma
`ISize.toInt64_inj` (`toInt64_lt`, `toInt64_le`) of the relation. -/
def signedCompareTheorem (s : Signed) (op : Operation) (relation : String) : MacroM Command := do
  let first := mkIdent `first
  let second := mkIdent `second
  let lhs := mkIdent `lhs
  let rhs := mkIdent `rhs
  let distinct := mkIdent `distinct
  let distinctTemporaries := mkIdent `distinctTemporaries
  let numBits := mkIdent `numBits
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let decision ← `(@decide $(← relationTerm relation a b) ($(s.const op.name) $a $b))
  let symm ← `($(mkCIdent ``Ne.symm) $distinct)
  let premise : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← if s.platform then
      pure #[← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64))]
    else pure #[]
  let proof ← if s.platform then
      let fixed := s.fixed
      let toFixed := s.const ("to" ++ fixed.type)
      let fixedTheorem := mkCIdent (`CertiLean.Tactic.Header ++ .mkSimple fixed.type ++
        .mkSimple ("computes_" ++ op.name))
      let transfer := mkCIdent (`CertiLean.Tactic.Header ++ .mkSimple s.type ++
        .mkSimple ("computes_of_to" ++ fixed.type))
      `($transfer $numBits $(s.const ("to" ++ fixed.type ++ "_" ++ relationLemma relation))
          ($fixedTheorem $distinct $distinctTemporaries ($toFixed $a) ($toFixed $b)))
    else `(by header_signed_compare [$distinct:term, $symm:term, $distinctTemporaries:term])
  signedHeaderCommand s op.name op.symbol
    s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` and `b` returns the Boolean of \
      `{s.type}.{op.name} a b` as a `uint8_t`\
      {if s.platform then ", when `System.Platform.numBits = 64`" else ""}."
    ((← modelBinders) ++ #[← `(bracketedBinder| {$first $second : $ident})] ++ premise ++
      #[← `(bracketedBinder| ($distinct : $first ≠ $second)),
      ← `(bracketedBinder| {$lhs $rhs : $ident}),
      ← `(bracketedBinder| ($distinctTemporaries : $lhs ≠ $rhs)),
      ← `(bracketedBinder| ($a $b : $(mkCIdent (.mkSimple s.type))))])
    (← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $(mkIdent `program)
      $(mkIdent `runtime) $(← signedCompareBody s relation first second lhs rhs)
      [$(← s.value a), $(← s.value b)]
      $(← Word.uint8.value (← `($(mkCIdent ``Bool.toUInt8) $decision)))))
    proof

/-- `signed_compare_header_theorems Int8` declares the header theorems `computes_decEq`,
`computes_decLt` and `computes_decLe` of the comparisons of the signed type `Int8` (or `Int16`,
`Int32`, `Int64`, `ISize`) in the current namespace, each with its attribute `@[header_row]`. -/
elab "signed_compare_header_theorems " type:ident : command => do
  let some s := Signed.find? type.getId Signed.compared
    | throwErrorAt type "{type.getId} is not a signed type of the comparisons (Int8, Int16, Int32, \
        Int64, ISize)"
  for (t, op, relation) in signedComparisons do
    if t == s then
      elabCommand (← liftMacroM (signedCompareTheorem s op relation))

end
end CertiLean.Tactic.Header.Generate

namespace CertiLean.Tactic.Header.Int8

signed_compare_header_theorems Int8

end CertiLean.Tactic.Header.Int8

namespace CertiLean.Tactic.Header.Int16

signed_compare_header_theorems Int16

end CertiLean.Tactic.Header.Int16

namespace CertiLean.Tactic.Header.Int32

signed_compare_header_theorems Int32

end CertiLean.Tactic.Header.Int32

namespace CertiLean.Tactic.Header.Int64

signed_compare_header_theorems Int64

end CertiLean.Tactic.Header.Int64

namespace CertiLean.Tactic.Header.ISize

signed_compare_header_theorems ISize

end CertiLean.Tactic.Header.ISize
