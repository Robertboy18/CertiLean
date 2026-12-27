/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.ObjectTagDefinitions
public import CertiLean.Runtime.Header.Inline.Original.ScalarEval

/-!
# The Clight1 `lean_unbox` and `lean_obj_tag` on an immediate

Runs of the Clight1 bodies of `ObjectTagDefinitions` on the tagged word `2 * payload + 1` of a
payload `payload < 2 ^ 63`, the word that `lean_box(payload)` produces on LP64:

* `IsScalarRuntimeLayer.unbox_taggedWord` and `shift_taggedWord`: the unsigned right shift by one,
  as a word operation and as the CompCert 3.18 Clight `>>` on `unsigned long`, gives `payload`;
* `IsScalarRuntimeLayer.cast_payload_uint32`: for every `payload`, the cast of the word `payload`
  from `unsigned long` to `unsigned` gives `UInt32.ofNat payload`, its low 32 bits;
* `Clight1Execution.ObjectTag.unbox_tagged_steps`: the call of the Clight1 `lean_unbox` returns
  `payload` in two silent steps;
* `Clight1Execution.ObjectTag.objectTag_tagged_steps`: in a program whose definitions have distinct
  names and contain the internal `lean_is_scalar` of the unmodified header and the Clight1
  `lean_unbox`, the call of the Clight1 `lean_obj_tag` returns `UInt32.ofNat payload` in 19 silent
  steps, through the scalar branch; it also assumes that the parameter differs from the three
  temporaries and from the names of the two callees.

Both runs hold for every runtime interface and continuation and keep every existing block.
Heap objects, and so `lean_ptr_tag`, are not covered.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- `lean_unbox` shifts the tagged word of `payload` back to `payload`. -/
theorem unbox_taggedWord
    (payload : Nat)
    (payload_lt : payload < 2 ^ 63) :
    Word64.ofBits
        (FixedWidth.unsignedShiftRight
          (UInt64.ofNat (2 * payload + 1)).toBitVec 1) =
      UInt64.ofNat payload := by
  apply UInt64.toNat_inj.mp
  simp only [Word64.ofBits, FixedWidth.unsignedShiftRight,
    UInt64.toNat_ofBitVec, BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec,
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

/-- The `lean_unbox` shift of CompCert 3.18 on the tagged word of `payload`. -/
theorem shift_taggedWord
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat)
    (payload_lt : payload < 2 ^ 63) :
    (clightModel program runtime).binary .shiftRight
        (.long (UInt64.ofNat (2 * payload + 1)))
        (.long .unsigned Clight.noAttr) (.int (UInt32.ofNat 1))
        (.int .i32 .signed Clight.noAttr) memory =
      some (.long (UInt64.ofNat payload)) := by
  have step :
      (clightModel program runtime).binary .shiftRight
          (.long (UInt64.ofNat (2 * payload + 1)))
          (.long .unsigned Clight.noAttr) (.int (UInt32.ofNat 1))
          (.int .i32 .signed Clight.noAttr) memory =
        some
          (.long
            (Word64.ofBits
              (FixedWidth.unsignedShiftRight
                (UInt64.ofNat (2 * payload + 1)).toBitVec 1))) :=
    rfl
  rw [step, unbox_taggedWord payload payload_lt]

/-- The `size_t` to `unsigned` return cast of `lean_obj_tag` keeps the low 32 bits of the
payload, `UInt32.ofNat payload`. -/
theorem cast_payload_uint32
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (memory : Memory.State)
    (payload : Nat) :
    (clightModel program runtime).cast (.long (UInt64.ofNat payload))
        (.long .unsigned Clight.noAttr) (.int .i32 .unsigned Clight.noAttr)
        memory =
      some (.int (UInt32.ofNat payload)) := by
  have step :
      (clightModel program runtime).cast (.long (UInt64.ofNat payload))
          (.long .unsigned Clight.noAttr) (.int .i32 .unsigned Clight.noAttr)
          memory =
        some (.int (Word64.toInt .i32 .unsigned (UInt64.ofNat payload))) :=
    rfl
  rw [step]
  simp [Word64.toInt, Word32.cast, Word64.lowWord]

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

namespace CertiLean.EmitC.GeneratedMain.Clight1Execution.ObjectTag

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open Concrete.Runtime.IsScalarRuntimeLayer

/-- `lean_unbox` shifts an immediate argument right by one and preserves the calling frame. -/
theorem unbox_tagged_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (ids : InlineHeaderClight.Identifiers) (payload : Nat) (bound : payload < 2 ^ 63)
    (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (Clight1Header.unboxFunction ids))
          [.long (UInt64.ofNat (2 * payload + 1))] continuation initial)
        [runtime.emptyTrace, runtime.emptyTrace]
        (.returning (.long (UInt64.ofNat payload)) continuation.callContinuation final) := by
  have shape : Clight1Header.unboxFunction ids = UIntHeaderClight.unaryFunction
      ids.projection.objectPointerType ScalarClight.uint64Type ids.projection.objectParameter
      (unboxExpression ids) := by
    exact congrArg (fun body => { Clight1Header.unboxFunction ids with body := body })
      (unboxFunction_body ids)
  rw [shape]
  apply unary_return_steps (.pointer _ _) (fun _ => rfl)
  intro reader temps memory read
  change reader ids.projection.objectParameter ids.projection.objectPointerType = _ at read
  simp only [unboxExpression, objectArgument, execStmt?, evalExpr?, Clight.Expr.typeOf,
    InlineHeaderClight.objectTagIdentifiers, ScalarClight.one, read]
  change ((clightModel program runtime).binary .shiftRight (.long _) ScalarClight.uint64Type
    (.int 1) ScalarClight.signedIntType memory >>= _ ) = _
  have shift : (clightModel program runtime).binary .shiftRight (.long (UInt64.ofNat (2 * payload + 1)))
      ScalarClight.uint64Type (.int 1) ScalarClight.signedIntType memory =
      some (.long (UInt64.ofNat payload)) := shift_taggedWord program runtime memory payload bound
  rw [shift]
  rfl

/-- The original `lean_obj_tag` on a boxed immediate returns its low 32 payload bits. -/
theorem objectTag_tagged_steps {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (ids : InlineHeaderClight.Identifiers) (scalarParameter : Clight.Ident)
    (parameterScalar : ids.projection.objectParameter ≠ ids.isScalarTemporary)
    (parameterPtrTag : ids.projection.objectParameter ≠ ids.pointerTagTemporary)
    (parameterUnbox : ids.projection.objectParameter ≠ ids.unboxTemporary)
    (scalarUnshadowed : ids.isScalar ≠ ids.projection.objectParameter)
    (unboxUnshadowed : ids.unbox ≠ ids.projection.objectParameter)
    (names : (program.input.definitions.map Prod.fst).Nodup)
    (scalarMember : (ids.isScalar, .function (.internal
        (OriginalScalarClight.function scalarParameter ids.projection.objectComposite))) ∈
      program.input.definitions)
    (unboxMember : (ids.unbox, .function (.internal (Clight1Header.unboxFunction ids))) ∈
      program.input.definitions)
    (payload : Nat) (bound : payload < 2 ^ 63) (initial : Memory.State) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      ClightSemantics.Steps (clightModel program runtime)
        (ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling (.internal (Clight1Header.objectTagFunction ids))
          [.long (UInt64.ofNat (2 * payload + 1))] continuation initial)
        (List.replicate 19 runtime.emptyTrace)
        (.returning (.int (UInt32.ofNat payload)) continuation.callContinuation final) := by
  let fn := Clight1Header.objectTagFunction ids
  let word := UInt64.ofNat (2 * payload + 1)
  have odd : word.toNat % 2 = 1 := by simp only [word, UInt64.toNat_ofNat']; omega
  have parameters : fn.parameters = [(ids.projection.objectParameter, ids.projection.objectPointerType)] := rfl
  have variables : fn.variables = [] := rfl
  obtain ⟨locals, temps, bodyMemory, entry⟩ := Laws.functionEntry_nonempty program runtime fn
    [.long word] initial (by simp [parameters, variables])
    (by simp only [parameters, List.mem_singleton]; rintro _ rfl; exact .pointer _ _) rfl
  obtain ⟨block, lookup, load⟩ := entry.singletonParameterDereference parameters rfl
    ((Laws.byValueAssignment program runtime).byValueReadback (.pointer _ _) (fun _ => rfl))
  have args : ClightSemantics.EvalExprList (clightModel program runtime) locals temps bodyMemory
      [objectArgument ids] [ids.projection.objectPointerType] [.long word] :=
    .cons (.lvalue (.local lookup) load) rfl .nil
  let scalar := (Laws.globalEnvironment program runtime bodyMemory).resolveFunctionMember names
    scalarMember locals (entry.localAbsent (by simpa [parameters, variables] using scalarUnshadowed))
  obtain ⟨afterScalar, frameScalar, scalarSteps⟩ := OriginalScalarClight.word_steps
    (program := program) (runtime := runtime) (parameter := scalarParameter)
    (object := ids.projection.objectComposite) word bodyMemory
  simp only [odd, BEq.rfl, Scalar.valueOfBool] at scalarSteps
  let unbox := (Laws.globalEnvironment program runtime afterScalar).resolveFunctionMember names
    unboxMember locals (entry.localAbsent (by simpa [parameters, variables] using unboxUnshadowed))
  have loadAfter : Memory.dereference ids.projection.objectPointerType afterScalar block
      Offset.zero .full (.long word) := by
    unfold Memory.dereference
    rw [← frameScalar.dereferenceLocation
      ((Memory.functionEntry_localAllocationInvariant program runtime entry).blockValid lookup)]
    exact load
  have laterArgs : ∀ currentTemps, ClightSemantics.EvalExprList (clightModel program runtime)
      locals currentTemps afterScalar [objectArgument ids] [ids.projection.objectPointerType]
      [.long word] := fun _ => .cons (.lvalue (.local lookup) loadAfter) rfl .nil
  obtain ⟨afterUnbox, frameUnbox, unboxSteps⟩ := unbox_tagged_steps
    (program := program) (runtime := runtime) ids payload bound afterScalar
  obtain ⟨final, free, frame⟩ := Memory.functionEntry_freeLocalsAfterPreservation program runtime
    entry (frameScalar.trans frameUnbox)
  refine ⟨final, frame, fun continuation => .cons (.internalFunction entry) ?_⟩
  rw [show fn.body = _ from clight1ObjectTagFunction_body ids parameterScalar parameterPtrTag parameterUnbox]
  refine .cons .sequence <| .cons .sequence <| .cons .skipSequence <| .cons
    (.call (argumentTypes := [ids.projection.objectPointerType]) (resultType := ScalarClight.uint8Type)
      (convention := Clight.defaultCallingConvention) rfl (scalar.evaluation temps) args scalar.findFunction rfl) ?_
  refine ClightSemantics.Steps.trans (scalarSteps _) ?_
  refine .cons .returnState <| .cons .skipSequence <| .cons (.ifThenElse (decision := true)
    (value := Value.int 1) (.temp ?_) rfl) ?_
  · simp only [ClightSemantics.setOptionalTemp, ClightSemantics.TempEnvironment.set, ite_true]
    rfl
  refine .cons .sequence <| .cons .sequence <| .cons .skipSequence <| .cons
    (.call (argumentTypes := [ids.projection.objectPointerType]) (resultType := ScalarClight.uint64Type)
      (convention := Clight.defaultCallingConvention) rfl (unbox.evaluation _) (laterArgs _) unbox.findFunction rfl) ?_
  refine ClightSemantics.Steps.trans (unboxSteps _) ?_
  refine .cons .returnState <| .cons .skipSequence <| .single
    (.returnSome (value := Value.long (UInt64.ofNat payload)) (.temp ?_)
      (cast_payload_uint32 program runtime afterUnbox payload) free)
  simp [ClightSemantics.setOptionalTemp, ClightSemantics.TempEnvironment.set]

end CertiLean.EmitC.GeneratedMain.Clight1Execution.ObjectTag
