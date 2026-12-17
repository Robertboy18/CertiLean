/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Concrete.TaggedWord
import CertiLean.Runtime.Header.Inline.BoxDefinitions
import CertiLean.Runtime.Header.Inline.UnaryReturn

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
