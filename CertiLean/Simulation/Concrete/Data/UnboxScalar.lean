/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Scalar.Unbox
public import CertiLean.Simulation.Concrete.Data.ScalarProjCall

/-!
# The bodies of the unboxes that read an object

`lean.h` defines `lean_unbox_uint64`, `lean_unbox_usize`, `lean_unbox_float` and
`lean_unbox_float32` by the body

    return lean_ctor_get_<type>(o, 0);

(lean.h:3253 to 3285). The header of a certified program declares the four by their prototypes, so
their calls are contracts (`Contract.ObjectUnbox`), while the getters that they call are Clight
functions of the program. `AllocatingBoxedScalar.getterRuns` proves that the contracts say what
these bodies do: on every block for which the contract admits the call, the getter at offset `0`
runs, returns the number of the contract, and keeps every existing block. What is left to trust is
the text of the four bodies.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Laws

/-- `lean_ctor_get_<type>` at the type of a boxed number, in the Clight form of the header: the
function that the body of `lean_unbox_<type>` in `lean.h` calls at offset `0`. -/
def AllocatingBoxedScalar.getter : AllocatingBoxedScalar → Clight.Function
  | .uint64 _ =>
      Clight1Header.scalarGetFunction ConstructorSetter.identifiers
        (ScalarSetHeaderClight.clightValueType .uint64)
  | .usize _ => Clight1Header.usizeGetFunction ConstructorSetter.identifiers
  | .float _ =>
      Clight1Header.scalarGetFunction ConstructorSetter.identifiers
        (ScalarSetHeaderClight.clightValueType .float)
  | .float32 _ =>
      Clight1Header.scalarGetFunction ConstructorSetter.identifiers
        (ScalarSetHeaderClight.clightValueType .float32)

/-- **The contracts of the four unboxes say what their bodies in `lean.h` do.** Let `block` be an
allocated block that holds the number of `scalar` at byte `8` (`loaded`), the premise under which
the contract of `lean_unbox_<type>` admits the call on `block` and returns this number
(`Contract.ObjectUnbox`). The body of `lean_unbox_<type>` is the call
`lean_ctor_get_<type>(o, 0)`. In every program with the inline header (`certificate`,
`composites_eq`), under every caller, the getter runs on these arguments, returns the same number,
and keeps every existing block. -/
theorem AllocatingBoxedScalar.getterRuns
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (scalar : AllocatingBoxedScalar) {memory : Memory.State} {block : Block}
    (valid : memory.validBlock block)
    (loaded :
      memory.load scalar.memoryChunk block AllocatingBoxedScalar.payloadOffset =
        some scalar.targetValue)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (temporary : Clight.Ident) :
    ∃ calleeMemory, memory.PreservesExistingBlocks calleeMemory ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal scalar.getter)
            [.pointer block Offset.zero, constructorNaturalValue 0]
            (.call (some temporary) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporary scalar.targetValue)
            calleeMemory) := by
  have atField : ∀ (type : ScalarFieldType) {value : Value},
      memory.load (ScalarSetRuntimeLayer.valueChunk type) block 8 = some value →
      Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) value →
      ∃ calleeMemory, memory.PreservesExistingBlocks calleeMemory ∧
        ∀ continuation : ClightSemantics.Continuation (clightModel program runtime), ∃ traces,
          ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling
              (.internal
                (Clight1Header.scalarGetFunction ConstructorSetter.identifiers
                  (ScalarSetHeaderClight.clightValueType type)))
              [.pointer block Offset.zero, constructorNaturalValue 0]
              (.call (some temporary) caller locals temps continuation) memory)
            traces
            (.executing caller .skip continuation locals (temps.set temporary value)
              calleeMemory) := by
    intro type value load canonical
    have dereference :
        Memory.dereference (ScalarSetHeaderClight.clightValueType type) memory block
          (ScalarSetRuntimeLayer.scalarOffset 0) .full value := by
      cases type <;> exact load
    obtain ⟨_, _, calleeMemory, ⟨execution⟩, preservation⟩ :=
      ConstructorSetter.exists_scalarGetExecution program runtime certificate composites_eq valid
        (by decide) dereference canonical
    exact ⟨calleeMemory, preservation, fun _ => ⟨_,
      (execution.callee (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
        ConstructorSetter.objectParameter_ne_temporary
        (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "offset" 0) temporary locals
        temps).execute caller _⟩⟩
  cases scalar with
  | uint64 word => exact atField .uint64 loaded trivial
  | float bits => exact atField .float loaded trivial
  | float32 bits => exact atField .float32 loaded trivial
  | usize word =>
      have dereference :
          Memory.dereference ProjectionHeaderClight.uint64Type memory block
            (Layout.constructorObjectFieldOffset 0) .full (.long word) := loaded
      obtain ⟨_, _, calleeMemory, ⟨execution⟩, preservation⟩ :=
        ConstructorSetter.exists_usizeGetExecution program runtime certificate composites_eq valid
          (by decide) dereference trivial
      exact ⟨calleeMemory, preservation, fun _ => ⟨_,
        (execution.callee (Program.GeneratedMainInlineHeader.sourceIdentifier_ne (by decide))
          ConstructorSetter.objectParameter_ne_temporary
          (LP64ClightContext.sourceIdentifier_ne_freshIdentifier "i" 0) temporary locals
          temps).execute caller _⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime
