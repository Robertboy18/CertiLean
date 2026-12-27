/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.DecDefinitions
public import CertiLean.Runtime.Header.Inline.Original.ScalarEval

/-!
# The Clight1 `lean_dec` on an immediate

`lean_dec(o)` of Lean 4.37's `lean.h` calls `lean_dec_ref(o)` only when `lean_is_scalar(o)` is
false. `Clight1Execution.RefCount.dec_odd_word_steps`: in a program whose definitions have distinct
names and that defines `lean_is_scalar` as the internal function of the unmodified header
(`OriginalScalarClight.function`), the call of the Clight1 `lean_dec`
(`DataRuntimeHeaderClight.decFunction`) on an odd 64-bit integer word returns an undefined value in
9 silent steps, for every runtime interface and call continuation, without calling `lean_dec_ref`,
and keeps every existing block. It also assumes that the call temporary and `lean_is_scalar` differ
from the parameter. Pointer arguments are not covered.
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- On an odd word, `lean_dec` calls the original internal `lean_is_scalar` and skips
`lean_dec_ref`. Neither a reference-count contract nor an external scalar test is needed. -/
theorem dec_odd_word_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (ids : CtorReleaseHeaderClight.Identifiers) (scalarParameter : Clight.Ident)
    (distinct : ids.projection.callTemporary ≠ ids.projection.objectParameter)
    (unshadowed : ids.isScalar ≠ ids.projection.objectParameter)
    (names : (program.input.definitions.map Prod.fst).Nodup)
    (member : (ids.isScalar, .function (.internal
        (OriginalScalarClight.function scalarParameter ids.projection.objectComposite))) ∈
      program.input.definitions)
    (word : UInt64) (odd : word.toNat % 2 = 1) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        continuation.IsCall → ClightSemantics.Steps (clightModel program runtime)
          (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
          (.calling (.internal (DataRuntimeHeaderClight.decFunction ids)) [.long word]
            continuation initial) (List.replicate 9 runtime.emptyTrace)
          (.returning Value.undefined continuation final) := by
  let fn := DataRuntimeHeaderClight.decFunction ids
  have parameters : fn.parameters =
      [(ids.projection.objectParameter, ids.projection.objectPointerType)] := rfl
  have variables : fn.variables = [] := rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ := Laws.functionEntry_nonempty program runtime fn
    [.long word] initial (by simp [parameters, variables])
    (by simp only [parameters, List.mem_singleton]; rintro _ rfl; exact .pointer _ _) rfl
  obtain ⟨block, lookup, load⟩ := entry.singletonParameterDereference parameters rfl
    ((Laws.byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  have args : ClightSemantics.EvalExprList (clightModel program runtime) locals temps bodyMemory
      [objectArgument ids] [ids.projection.objectPointerType] [.long word] :=
    .cons (.lvalue (.local lookup) load) rfl .nil
  let resolution := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember names
    member locals (entry.localAbsent (by simpa [parameters, variables] using unshadowed))
  obtain ⟨afterScalar, preserved, scalarSteps⟩ := OriginalScalarClight.word_steps
    (program := program) (runtime := runtime) (parameter := scalarParameter)
    (object := ids.projection.objectComposite) word bodyMemory
  simp only [odd, BEq.rfl, Scalar.valueOfBool] at scalarSteps
  obtain ⟨final, free, frame⟩ := Memory.functionEntry_freeLocalsAfterPreservation
    program runtime entry preserved
  refine ⟨final, frame, ?_⟩
  intro continuation call
  refine .cons (.internalFunction entry) ?_
  rw [show fn.body = _ from decFunction_body ids distinct]
  refine .cons .sequence <| .cons (.call (argumentTypes := [ids.projection.objectPointerType])
    (resultType := ScalarClight.uint8Type) (convention := Clight.defaultCallingConvention)
    rfl (resolution.evaluation temps) args resolution.findFunction rfl) ?_
  refine ClightSemantics.Steps.trans (scalarSteps _) ?_
  refine .cons .returnState <| .cons .skipSequence <| .cons (.ifThenElse (decision := false)
    (value := Value.int 0) (.unary (value := Value.int 1) (.temp ?_) rfl) rfl) <|
    .single (.skipCall call free)
  simp only [ClightSemantics.setOptionalTemp, ClightSemantics.TempEnvironment.set, ite_true]
  rfl

end CertiLean.EmitC.GeneratedMain.Clight1Execution.RefCount
