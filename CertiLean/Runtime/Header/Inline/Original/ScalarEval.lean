/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Original.Scalar
public import CertiLean.Runtime.Header.Inline.UnaryReturn

/-!
# Evaluating the Clight1 `lean_is_scalar`

Runs of `OriginalScalarClight.function`, the Clight1 body of `lean_is_scalar` of the unmodified
header, in the CompCert 3.18 Clight model of every program and runtime interface:

* `exec_word`: when the parameter holds a 64-bit integer word `word`, the body returns
  `Scalar.valueOfBool (word.toNat % 2 == 1)`, after the conversion to `uint8_t`;
* `exec_pointer`: when the parameter holds a pointer, the body has no result: the model does not
  mask the address of a block;
* `word_steps`: the call of the function on an integer word returns its low bit in two silent steps,
  for every continuation, and keeps every existing block.

So this body decides only integer words; it does not give the test on a heap object.
-/

@[expose] public section

namespace CertiLean.EmitC.OriginalScalarClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {parameter object : Clight.Ident}
  {var : Clight.Ident → Clight.CType → Option Value}
  (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) (memory : Memory.State)

/-- The original header tests the low bit of a word, including the return conversion to `uint8_t`. -/
theorem exec_word (word : UInt64)
    (read : var parameter (UIntHeaderClight.objectPointer object) = some (.long word)) :
    execStmt? (clightModel program runtime) var (function parameter object).returnType memory
      (function parameter object).body temps =
        some (.returned (Scalar.valueOfBool (word.toNat % 2 == 1))) := by
  simp only [function, UIntHeaderClight.unaryFunction, execStmt?, evalExpr?, read, Clight.Expr.typeOf]
  have bound := Nat.mod_lt word.toNat (by decide : 0 < 2)
  have mask : FixedWord.bitAnd word (1 : UInt64) = UInt64.ofNat (word.toNat % 2) := by
    apply UInt64.toNat_inj.mp
    simp [FixedWord.bitAnd, FixedWidth.bitAnd, Word64.ofBits, UInt64.toNat_ofNat]
    omega
  change ((clightModel program runtime).cast
    (Scalar.valueOfBool (FixedWord.equal (FixedWord.bitAnd word 1) (1 : UInt64)))
    UIntHeaderClight.intType ScalarClight.uint8Type memory).map
      (Outcome.returned (model := clightModel program runtime)) = _
  rw [mask]
  have cases : word.toNat % 2 = 0 ∨ word.toNat % 2 = 1 := by omega
  rcases cases with parity | parity <;> rw [parity] <;> rfl

/-- A heap block is not an integer word: the original expression cannot mask its address. -/
theorem exec_pointer (block : Block) (offset : Offset)
    (read : var parameter (UIntHeaderClight.objectPointer object) = some (.pointer block offset)) :
    execStmt? (clightModel program runtime) var (function parameter object).returnType memory
      (function parameter object).body temps = none := by
  simp only [function, UIntHeaderClight.unaryFunction, execStmt?, evalExpr?, read, Clight.Expr.typeOf]
  rfl

/-- The original internal test on a word returns its low bit in two silent Clight1 steps. -/
theorem word_steps (word : UInt64) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (function parameter object)) [.long word] continuation initial)
        [runtime.emptyTrace, runtime.emptyTrace]
        (.returning (Scalar.valueOfBool (word.toNat % 2 == 1)) continuation.callContinuation final) :=
  unary_return_steps (.pointer _ _) (fun _ => rfl)
    (fun _ temps memory read => exec_word temps memory word read) initial

end CertiLean.EmitC.OriginalScalarClight
