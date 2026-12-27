/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.SignedCompare

/-!
# The bitwise operations of the signed integer types of `lean.h`

`lean.h` defines `lean_intN_land`, `lean_intN_lor`, `lean_intN_xor` and `lean_intN_complement`
at `N` = 8, 16, 32 and 64 as `intN_t lhs = (intN_t)a1; intN_t rhs = (intN_t)a2;
return (uintN_t)(lhs op rhs);` and `intN_t arg = (intN_t)a; return (uintN_t)(~arg);` on the bits
of the arguments (`SignedHeaderClight.bitwise` and `SignedHeaderClight.complement` of
`Runtime.Header.Inline.SignedBitwise`). For each of the sixteen, `IntN.computes_land`
(`computes_lor`, `computes_xor`, `computes_complement`) states that this body, run by the
concrete model `Concrete.clightModel program runtime` on the values of the bits of `a b : IntN`,
returns the bits of `IntN.land a b` (of `IntN.lor a b`, `IntN.xor a b`, `IntN.complement a`),
for all `a` and `b`, all distinct parameter identifiers and all distinct temporaries (the
complement has one parameter and one temporary, which need not differ). These are the functions
that `lean.h` gives the `@[extern]` declarations `Int8.land`, ..., `Int64.complement` of
`Init.Data.SInt.Basic`. In CompCert the casts to `signed char` and `short` are the sign
extensions `Word32.cast .i8 .signed` and `Word32.cast .i16 .signed`, the casts to `int` and
`long` keep the word, the operations are `FixedWord.bitAnd` … `FixedWord.bitNot` at the promoted type
(`int`, or `long` at `int64_t`), and the cast back to `uintN_t` keeps the low `N` bits (the zero
extension `Word32.cast .i8 .unsigned` at 8 bits, `.i16` at 16, the word itself at 32 and 64): on
the low `N` bits a sign extension is the identity, so the result is the operation on the bits
(`header_signed_bitwise` proves this bit by bit).

`header_signed_bitwise` proves each theorem, and `signed_bitwise_header_theorems Int8` (and at
`Int16`, `Int32`, `Int64`, `ISize`) generates the four theorems of a type with their attributes
`@[header_row]`, one command per type for the four bitwise operations of the table of
`Tactic.Header.Generate` (`land`, `lor`, `xor`, `complement`).

The bitwise operations of `ISize`, `lean_isize_land`, `_lor`, `_xor` and `_complement`
(`lean.h` lines 3130-3171), have the bodies of `lean_int64_*`: `ptrdiff_t` is `long` and `size_t`
is `unsigned long` on the LP64 targets. `lean.h` passes an `ISize` as the `size_t` of its bits,
`.long a.toUSize.toUInt64`, which on 64-bit targets (`System.Platform.numBits = 64`) is the
`uint64_t` of `a.toInt64` (`ISize.toUSize_toUInt64`), and `ISize.toInt64` commutes with the four
operations (`ISize.toInt64_and`, `ISize.toInt64_or`, `ISize.toInt64_xor` of the core library and
`ISize.toInt64_not`), so `ISize.computes_land` (`computes_lor`, `computes_xor`,
`computes_complement`) is the theorem of `Int64` at `a.toInt64` and `b.toInt64`
(`ISize.computes_word_of_toInt64`), under the premise `System.Platform.numBits = 64`: a family of
rows for 64-bit targets only, as the comparisons of `Simulation.Rows.SignedCompare`.

Not here: the shifts, whose bodies take the shift amount `smod N`, are rows of
`Simulation.Rows.SignedShift` and `Tactic.Header.SizeShift` from the same table, and the division
and remainder of the signed types, whose bodies test `rhs == 0` and widen, rows of
`Simulation.Rows.SignedArithmetic`.

The 20 bodies are entries of the lowering table `UIntHeaderClight.definitions`
(`signed_bitwise_definitions%`) and the 20 rows are rows of `Source.Header.rowTable`
(`signed_bitwise_source_rows`, `signed_bitwise_rows%`), all generated from the one table
`Tactic.Header.Generate.signedBitwiseRows` with the bodies `signedBitwiseBody`, so
`lake exe certify` relates a call of `lean_intN_land` … `lean_isize_complement` to its row.
-/

@[expose] public section

namespace CertiLean.Tactic.Header

open CertiLean.CompCert.V318 in
/-- A bitwise operation of Clight (`&`, `|`, `^`) is CompCert's usual binary arithmetic: both
operands are cast to their common type and the operation is taken there
(`Scalar.binaryArithmetic`). `header_signed_bitwise` rewrites by this equation before `simp`
unfolds `Scalar.binary` (`header_simp`), so that its proofs state the step instead of leaving it
to the kernel as a conversion at the words of the row; it introduces the memory of the body at
the type `Concrete.Memory.State` (the memory of `clightModel`), which `simp` needs to unify the
equation with the body's `Scalar.binary`. -/
theorem binary_bitwise {Memory : Type} (context : Concrete.Scalar.Context Memory)
    {operation : Clight.BinaryOperation}
    (bitwise : operation = .and ∨ operation = .or ∨ operation = .xor)
    (left : Concrete.Value) (leftType : Clight.CType) (right : Concrete.Value)
    (rightType : Clight.CType) (memory : Memory) :
    Concrete.Scalar.binary context operation left leftType right rightType memory =
      Concrete.Scalar.binaryArithmetic context operation left leftType right rightType memory := by
  rcases bitwise with rfl | rfl | rfl <;> rfl

end CertiLean.Tactic.Header

/-- Prove `Computes program runtime (SignedHeaderClight.bitwise ..) [a, b] v` or
`Computes program runtime (SignedHeaderClight.complement ..) [a] v` for a bitwise operation of a
signed type of `lean.h` at all arguments, with the distinctness of the parameters (both ways) and
of the temporaries in the context: the body runs (`computes_of_execStmt?`), its parameters are
casted (`UIntWidth.castedValue`), and the returned word is the operation on the bits, compared
bit by bit after the sign extensions and the zero extension of the casts. -/
macro "header_signed_bitwise" : tactic =>
  `(tactic| (
    refine CertiLean.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, CertiLean.EmitC.SignedHeaderClight.bitwise,
        CertiLean.EmitC.SignedHeaderClight.complement, *])
      (CertiLean.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [CertiLean.Runtime.Header.Inline.ParametersCasted, header_simp,
        CertiLean.EmitC.SignedHeaderClight.bitwise,
        CertiLean.EmitC.SignedHeaderClight.complement]
      and_intros <;> first
        | trivial
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint8.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint16.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint32.castedValue _
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint64.castedValue _
    · intro (_ : CertiLean.CompCert.V318.Concrete.Memory.State) _
      simp [↓ CertiLean.Tactic.Header.binary_bitwise, header_simp,
        CertiLean.EmitC.SignedHeaderClight.bitwise,
        CertiLean.EmitC.SignedHeaderClight.complement,
        CertiLean.EmitC.SignedHeaderClight.lift, CertiLean.EmitC.SignedHeaderClight.promoted,
        CertiLean.EmitC.ScalarClight.signedIntType, *,
        CertiLean.CompCert.V318.Concrete.FixedWidth.signExtend,
        CertiLean.CompCert.V318.Concrete.Word32.cast,
        CertiLean.CompCert.V318.Concrete.Word32.ofBits]
      all_goals
        (try simp only [← UInt32.toUInt32_toUInt16, ← UInt32.toUInt32_toUInt8,
          UInt16.toUInt16_toUInt32, UInt8.toUInt8_toUInt32]) <;>
        (first | apply UInt32.toBitVec_inj.mp | apply UInt64.toBitVec_inj.mp) <;>
        (try simp only [UInt32.toBitVec_toUInt16, UInt32.toBitVec_toUInt8,
          UInt16.toBitVec_toUInt32, UInt8.toBitVec_toUInt32,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitAnd,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitOr,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitXor,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitNot,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitAnd,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitOr,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitXor,
          CertiLean.CompCert.V318.Concrete.FixedWord.bitNot,
          CertiLean.CompCert.V318.Concrete.Word32.cast,
          CertiLean.CompCert.V318.Concrete.FixedWord.toBits,
          CertiLean.CompCert.V318.Concrete.FixedWord.ofBits,
          CertiLean.CompCert.V318.Concrete.Word32.ofBits,
          CertiLean.CompCert.V318.Concrete.Word64.ofBits,
          CertiLean.CompCert.V318.Concrete.FixedWidth.bitAnd,
          CertiLean.CompCert.V318.Concrete.FixedWidth.bitOr,
          CertiLean.CompCert.V318.Concrete.FixedWidth.bitXor,
          CertiLean.CompCert.V318.Concrete.FixedWidth.bitNot,
          CertiLean.CompCert.V318.Concrete.FixedWidth.zeroExtend,
          CertiLean.CompCert.V318.Concrete.FixedWidth.signExtend,
          Int8.land, Int8.lor, Int8.xor, Int8.complement,
          Int16.land, Int16.lor, Int16.xor, Int16.complement,
          Int32.land, Int32.lor, Int32.xor, Int32.complement,
          Int64.land, Int64.lor, Int64.xor, Int64.complement,
          Int8.toBitVec_toUInt8, Int16.toBitVec_toUInt16, Int32.toBitVec_toUInt32,
          Int64.toBitVec_toUInt64]) <;>
        ext i hi <;>
        simp [BitVec.getElem_setWidth, BitVec.getElem_signExtend, BitVec.getLsbD_signExtend,
          BitVec.getLsbD_setWidth, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor,
          BitVec.getElem_not, BitVec.msb_signExtend] <;>
        by_cases h8 : i < 8 <;> by_cases h16 : i < 16 <;> by_cases h32 : i < 32 <;>
          (try simp [h8, h16, h32, Nat.le_of_not_lt, BitVec.getLsbD_of_ge]) <;> omega))

namespace CertiLean.Tactic.Header.ISize

open CertiLean.CompCert.V318 CertiLean.Runtime.Header.Inline

/-- `ISize.toInt64` commutes with the complement (the core library states it at `toInt8`,
`toInt16` and `toInt32`). -/
theorem toInt64_not (a : _root_.ISize) : (~~~a).toInt64 = ~~~a.toInt64 :=
  Int64.toBitVec_inj.1 (by simp [System.Platform.numBits_pos])

/-- On 64-bit targets (`System.Platform.numBits = 64`), a body that returns the `uint64_t` word of
`d` from the `uint64_t` words of the `toInt64` of the arguments `args` returns the `size_t` word
of `c` from their `size_t` words, when `c.toInt64 = d` (`toUSize_toUInt64`). -/
theorem computes_word_of_toInt64 (numBits : System.Platform.numBits = 64)
    {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {args : List _root_.ISize} {c : _root_.ISize} {d : Int64}
    (toInt64 : c.toInt64 = d)
    (computes : Computes program runtime function
      (args.map fun a => .long a.toInt64.toUInt64) (.long d.toUInt64)) :
    Computes program runtime function (args.map fun a => .long a.toUSize.toUInt64)
      (.long c.toUSize.toUInt64) := by
  subst toInt64
  simpa only [toUSize_toUInt64 numBits] using computes

end CertiLean.Tactic.Header.ISize

namespace CertiLean.Tactic.Header.Generate
meta section

open Lean Elab Command

/-- The lemma `ISize.toInt64_and` (`_or`, `_xor` of the core library, `ISize.toInt64_not` of
this module) of the bitwise operation `name`: `ISize.toInt64` commutes with it. -/
def toInt64Lemma (name : String) : Ident :=
  if name == "complement" then mkCIdent `CertiLean.Tactic.Header.ISize.toInt64_not
  else mkCIdent (.str `ISize ("toInt64_" ++ bitwiseName name))

/-- The theorem `computes_name` of the bitwise operation `op` at the signed type `s`: the Clight
body `SignedHeaderClight.bitwise` (for `land`, `lor`, `xor`) or `SignedHeaderClight.complement`
at the Clight type of the signed word and the width of the body of the bits (`Word.bodyWord`), on
the bits of the arguments, returns the bits of the Lean function, by `header_signed_bitwise`. At a
type of 64-bit targets (`ISize`) the theorem assumes `System.Platform.numBits = 64` and is that
of the type `s.fixed` (`Int64`) at the conversions `a.toInt64` and `b.toInt64`, by
`ISize.computes_word_of_toInt64` and the lemma `toInt64Lemma` of the operation. -/
def signedBitwiseTheorem (s : Signed) (op : Operation) : MacroM Command := do
  let first := mkIdent `first
  let second := mkIdent `second
  let lhs := mkIdent `lhs
  let rhs := mkIdent `rhs
  let arg := mkIdent `arg
  let distinct := mkIdent `distinct
  let distinctTemporaries := mkIdent `distinctTemporaries
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let type := mkCIdent (.mkSimple s.type)
  let numBits := mkIdent `numBits
  let computes := mkCIdent `CertiLean.Runtime.Header.Inline.Computes
  let program := mkIdent `program
  let runtime := mkIdent `runtime
  let function := s.const op.name
  let premise : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) ← if s.platform then
      pure #[← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64))]
    else pure #[]
  let note := if s.platform then ", when `System.Platform.numBits = 64`" else ""
  let toFixed := s.const ("to" ++ s.fixed.type)
  let fixedTheorem := mkCIdent (`CertiLean.Tactic.Header ++ .mkSimple s.fixed.type ++
    .mkSimple ("computes_" ++ op.name))
  let transfer := mkCIdent `CertiLean.Tactic.Header.ISize.computes_word_of_toInt64
  match op.shape with
  | .binary =>
    signedHeaderCommand s op.name op.symbol
      s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` and `b` returns the bits of \
        `{s.type}.{op.name} a b`{note}."
      ((← modelBinders) ++ #[← `(bracketedBinder| {$first $second : $ident})] ++ premise ++
        #[← `(bracketedBinder| ($distinct : $first ≠ $second)),
        ← `(bracketedBinder| {$lhs $rhs : $ident}),
        ← `(bracketedBinder| ($distinctTemporaries : $lhs ≠ $rhs)),
        ← `(bracketedBinder| ($a $b : $type))])
      (← `($computes $program $runtime $(← signedBitwiseBody s op #[first, second, lhs, rhs])
        [$(← s.value a), $(← s.value b)] $(← s.value (← `($function $a $b)))))
      (← if s.platform then
          `($transfer $numBits (args := [$a, $b]) ($(toInt64Lemma op.name) $a $b)
            ($fixedTheorem $distinct $distinctTemporaries ($toFixed $a) ($toFixed $b)))
        else `(by have := $(mkCIdent ``Ne.symm) $distinct; header_signed_bitwise))
  | .unary =>
    signedHeaderCommand s op.name op.symbol
      s!"`lean_{s.symbol}_{op.symbol}` on the bits of `a` returns the bits of \
        `{s.type}.{op.name} a`{note}."
      ((← modelBinders) ++ #[← `(bracketedBinder| {$first $arg : $ident})] ++ premise ++
        #[← `(bracketedBinder| ($a : $type))])
      (← `($computes $program $runtime $(← signedBitwiseBody s op #[first, arg])
        [$(← s.value a)] $(← s.value (← `($function $a)))))
      (← if s.platform then
          `($transfer $numBits (args := [$a]) ($(toInt64Lemma op.name) $a)
            ($fixedTheorem ($toFixed $a)))
        else `(by header_signed_bitwise))
  | _ => Macro.throwError s!"{s.type}.{op.name} is neither binary nor unary"

/-- `signed_bitwise_header_theorems Int8` declares the header theorems `computes_land`,
`computes_lor`, `computes_xor` and `computes_complement` of the bitwise operations of the signed
type `Int8` (or `Int16`, `Int32`, `Int64`, `ISize`) in the current namespace, each with its
attribute `@[header_row]`. -/
elab "signed_bitwise_header_theorems " type:ident : command => do
  let some s := Signed.find? type.getId Signed.compared
    | throwErrorAt type "{type.getId} is not a signed type of the bitwise operations (Int8, \
        Int16, Int32, Int64, ISize)"
  for op in signedBitwiseOperations do
    elabCommand (← liftMacroM (signedBitwiseTheorem s op))

end
end CertiLean.Tactic.Header.Generate

namespace CertiLean.Tactic.Header.Int8

signed_bitwise_header_theorems Int8

end CertiLean.Tactic.Header.Int8

namespace CertiLean.Tactic.Header.Int16

signed_bitwise_header_theorems Int16

end CertiLean.Tactic.Header.Int16

namespace CertiLean.Tactic.Header.Int32

signed_bitwise_header_theorems Int32

end CertiLean.Tactic.Header.Int32

namespace CertiLean.Tactic.Header.Int64

signed_bitwise_header_theorems Int64

end CertiLean.Tactic.Header.Int64

namespace CertiLean.Tactic.Header.ISize

signed_bitwise_header_theorems ISize

end CertiLean.Tactic.Header.ISize
