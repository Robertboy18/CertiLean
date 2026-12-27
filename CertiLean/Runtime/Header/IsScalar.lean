/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Steps
public import CertiLean.Runtime.Lowering.Scalar

/-!
# The adapted `lean_is_scalar` boundary

Lean 4.37.0's `lean.h` defines

    static inline uint8_t lean_is_scalar(lean_object * o) {
      return ((size_t)(o) & 1) == 1;
    }

CompCert 3.18 keeps a heap pointer cast to `size_t` as a pointer value, and
`Cop.sem_and` has no result on a pointer, so the unchanged body has no CompCert execution on any
heap object.

The toolchain's `lean.h` has no `LEAN_COMPCERT` branch. The verified build therefore first applies
an adaptation patch that adds one, then compiles the patched header with `-DLEAN_COMPCERT`. Under
that macro the header only declares `lean_is_scalar`, CompCert's frontend turns the declaration into an
`EF_external "lean_is_scalar"` global, and the helper itself is linked from a C file compiled by
the system C compiler. No other header function changes; the ones that test for scalars keep
calling `lean_is_scalar`, now through the external.

This module fixes the declaration and states the external-call
specification for an abstract Clight model. The concrete CompCert relation,
the assumption it rests on, and the reason that assumption holds on the
target machine are in
`CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer`.
-/

@[expose] public section

namespace CertiLean.EmitC.AdaptedHeader

open CertiLean.CompCert.V318

-- `uint8_t`, the result type of `lean_is_scalar`.
export CertiLean.EmitC.ScalarClight (uint8Type)

/-- CompCert's signature of `uint8_t lean_is_scalar(lean_object *)` on LP64. -/
def isScalarSignature : Clight.Signature where
  arguments := [.pointer]
  result := .int8Unsigned

/-- The external function CompCert emits for the adapted declaration. -/
def isScalar : Clight.ExternalFunction :=
  .external "lean_is_scalar" isScalarSignature

/-- The global definition of the adapted helper at one `lean_object *` type. -/
def isScalarFundef (objectPointerType : Clight.CType) : Clight.Fundef :=
  .external isScalar [objectPointerType] uint8Type
    Clight.defaultCallingConvention

/--
The adapted helper `isScalarFundef objectPointerType` takes one `objectPointerType` argument and
returns `uint8Type`, with the default calling convention.
-/
@[simp]
theorem isScalarFundef_type (objectPointerType : Clight.CType) :
    ClightSemantics.fundefType (isScalarFundef objectPointerType) =
      .function [objectPointerType] uint8Type
        Clight.defaultCallingConvention := by
  rfl

/-- The external transition and the return to the caller. -/
def isScalarTraces (model : ClightSemantics.Model) : List model.Trace :=
  [model.emptyTrace, model.emptyTrace]

/--
One call of the adapted helper that stores its result in `result`. Given one
memory-preserving external transition without events, the callee runs from
the call state back to the caller's `skip`.
-/
theorem isScalar_steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {objectPointerType : Clight.CType}
    {objectValue resultValue : model.Value}
    {memory : model.Memory}
    (call :
      model.externalCall isScalar [objectValue] memory model.emptyTrace
        resultValue memory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (isScalarFundef objectPointerType) [objectValue]
        (.call (some result) caller callerLocals callerTemps
          continuation)
        memory)
      (isScalarTraces model)
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) memory) :=
  .cons (.externalFunction call) (.cons .returnState (.refl _))

/--
The external-call specification of the adapted helper in an abstract Clight
model, at the two object representations generated code passes to it:

* the tagged word `2 * payload + 1` built by `lean_box payload` returns 1;
* a heap object pointer at offset zero returns 0.

Both calls produce no event and leave memory unchanged. Nothing is said about
any other argument. `IsScalarRuntimeLayer.spec` proves this structure for the
concrete CompCert 3.18 model whose runtime includes the helper's relation.
-/
structure IsScalarSpec (model : ClightSemantics.Model) : Prop where
  tagged :
    ∀ (payload : Nat) (memory : model.Memory),
      model.externalCall isScalar
        [model.longValue (UInt64.ofNat (2 * payload + 1))]
        memory model.emptyTrace (model.intValue (UInt32.ofNat 1)) memory
  heap :
    ∀ (block : model.Block) (memory : model.Memory),
      model.externalCall isScalar
        [model.pointerValue block model.zeroOffset]
        memory model.emptyTrace (model.intValue (UInt32.ofNat 0)) memory

end CertiLean.EmitC.AdaptedHeader
