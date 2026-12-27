/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Concrete.TaggedWord
public import CertiLean.Runtime.Header.Inline.BoxDefinitions
public import CertiLean.Runtime.Header.Inline.UnaryReturn

/-!
# The run of the Clight1 `lean_box` on LP64

`Clight1.InitializationHeader.box_word_steps`: in a lowering context with 64-bit pointers, the
call of the Clight1 `lean_box` (`Clight1.InitializationHeader.boxFunction`) on any 64-bit word
`word` returns `taggedWord word.toNat`, the word `2 * word.toNat + 1` modulo `2 ^ 64`, in two
silent steps, for every program, runtime interface and continuation, and keeps every existing
block. The proof goes through `Concrete.Runtime.Clight1Literal.boxTaggedWord_eq_taggedWord` and
`unary_return_steps`.
-/

@[expose] public section

namespace CertiLean.EmitC.Clight1.InitializationHeader

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline

/-- On LP64, the internal `lean_box` tags any word in two silent transitions. -/
theorem box_word_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (context : ToClight.Context) (width : context.target.pointerBits = 64)
    (ids : InitializationHeaderClight.Identifiers) (word : UInt64) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (boxFunction context ids)) [.long word] continuation initial)
        [runtime.emptyTrace, runtime.emptyTrace]
        (.returning (.long (Concrete.Runtime.taggedWord word.toNat))
          continuation.callContinuation final) := by
  have size : InitializationHeaderClight.sizeType context = ScalarClight.uint64Type := by
    simp [InitializationHeaderClight.sizeType, width, ScalarClight.uint64Type]
  have shape : boxFunction context ids = UIntHeaderClight.unaryFunction
      (InitializationHeaderClight.sizeType context) (InitializationHeaderClight.objectPointerType context)
      ids.boxParameter (boxExpression context ids) := by rfl
  rw [shape, size, ← Concrete.Runtime.Clight1Literal.boxTaggedWord_eq_taggedWord]
  apply unary_return_steps (.long _ _) (fun _ => rfl)
  intro reader temps memory read
  change reader ids.boxParameter ScalarClight.uint64Type = some (.long word) at read
  simp only [boxExpression, InitializationHeaderClight.boxFunction,
    InitializationHeaderClight.boxExpression, RestoreLiftedBindings.expression,
    RestoreLiftedBindings.bindingType?, ite_true, size,
    execStmt?, evalExpr?, ScalarClight.one, Clight.Expr.typeOf, read]
  rfl

end CertiLean.EmitC.Clight1.InitializationHeader
