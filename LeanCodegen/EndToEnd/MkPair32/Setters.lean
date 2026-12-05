/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.MkPair32.Certificate
import LeanCodegen.Simulation.Concrete.Data.SetterHeader

/-!
# `mkPair32` with the Clight1 setter bodies

`MkPair32.checked` is the generated C file `output` of `mkPair32` assembled
with `DataSetterRuntimeHeaderClight.lp64Header`, the header that defines the
Clight1 bodies of `lean_ctor_set_usize` and `lean_ctor_set_uint8/16/32/64`:

* `Setters.emittedProgram`, the `EmittedProgram.Certificate` of `MkPair32.checked`;
* `Setters.scalarSetMember` and `Setters.usizeSetMember`, the setter bodies in
  `MkPair32.checked`; and
* `Setters.scalarSetCall_steps` and `Setters.usizeSetCall_steps`, the calls
  `lean_ctor_set_<T>(o, offset, v)` and `lean_ctor_set_usize(o, i, v)` of a
  caller run in `Concrete.clightModel MkPair32.checked`.
-/

namespace LeanCodegen.EndToEnd.MkPair32.Setters

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Correspondence
open LeanCodegen.EmitC.GeneratedMain

/-! ## The assembled program -/

/--
`checked` keeps the transparent generated-main helpers of the inline slice of
`header`.
-/
theorem emittedProgram :
    Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate
      checked :=
  Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofHeaderBoundary
    programCertificate checked_input
    (DataSetterRuntimeHeaderClight.inlineBoundaryCertificate_of_build
      clightContext [] header
      Concrete.Program.GeneratedMainInlineHeader.identifiers
      Concrete.Program.GeneratedMainInlineHeader.identifiers_eq
      Concrete.Program.GeneratedMainInlineHeader.pointerBits_eq
      Concrete.Program.GeneratedMainInlineHeader.leanObjectType_eq header_eq)

/-! ## The setter bodies -/

/--
`checked` defines the integer setter of `type` as the Clight1
`lean_ctor_set_<T>` at the identifiers `ConstructorSetter.identifiers`.
-/
theorem scalarSetMember
    {type : ScalarFieldType} {identifier : Clight.Ident}
    (resolved :
      DataSetterRuntimeHeaderClight.scalarSetIdentifier?
        ConstructorSetter.identifiers type = some identifier) :
    (identifier,
      .function (.internal (Clight1Header.scalarSetFunction
        ConstructorSetter.identifiers
        (ScalarSetHeaderClight.clightValueType type)))) ∈
      checked.input.definitions :=
  programCertificate.headerDefinition_mem
    (ConstructorSetter.setterBoundaryCertificate.scalarSetMember resolved)

/--
`checked` defines `lean_ctor_set_usize` as the Clight1 body at the identifiers
`ConstructorSetter.identifiers`.
-/
theorem usizeSetMember :
    (ConstructorSetter.identifiers.usizeSet,
      .function (.internal
        (Clight1Header.usizeSetFunction ConstructorSetter.identifiers))) ∈
      checked.input.definitions :=
  programCertificate.headerDefinition_mem
    ConstructorSetter.setterBoundaryCertificate.usizeSetMember

/-! ## The setter calls -/

/--
In `checked`, the call `lean_ctor_set_<T>(o, offset, v)` of the integer setter
of `type`, after the empty statement that precedes it, runs from the caller's
statement to the caller's next statement with the caller's locals and
temporaries, when the caller has no local at the setter's identifier, the
arguments evaluate to `o = (block, 0)`, `constructorNaturalValue offset` and
`v`, `block` is valid, `offset < 2 ^ 32`, `v` is canonical for the value type
and the assignment of `ScalarSetRuntimeLayer.Call.scalar` on the caller's
memory gives `assigned`; the final memory preserves every block of `assigned`.
-/
theorem scalarSetCall_steps
    (runtimeInterface : Runtime.Interface)
    {type : ScalarFieldType}
    {identifier : Clight.Ident}
    (resolved :
      DataSetterRuntimeHeaderClight.scalarSetIdentifier?
        ConstructorSetter.identifiers type = some identifier)
    {caller : Clight.Function}
    {callerLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtimeInterface)}
    {callerTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtimeInterface)}
    (localAbsent : callerLocals identifier = none)
    {memory assigned : Memory.State}
    {block : Block}
    {offset : Nat}
    {value : Value}
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel checked runtimeInterface)
        callerLocals callerTemps memory arguments
        [ProjectionHeaderClight.objectPointerType
            ConstructorSetter.identifiers.projection,
          ProjectionHeaderClight.uint32Type,
          ScalarSetHeaderClight.clightValueType type]
        [.pointer block Offset.zero, constructorNaturalValue offset, value])
    (valid : memory.validBlock block)
    (fit : offset < UInt32.size)
    (canonical :
      Scalar.CanonicalFor (ScalarSetHeaderClight.clightValueType type) value)
    (assignment :
      Memory.assign checked.composites
        (ScalarSetHeaderClight.clightValueType type)
        memory block (ScalarSetRuntimeLayer.scalarOffset offset) .full value
        assigned) :
    ∃ traces finalMemory,
      (∀ continuation :
          ClightSemantics.Continuation (clightModel checked runtimeInterface),
        ClightSemantics.Steps (clightModel checked runtimeInterface)
          (Laws.Clight1FunctionEntry checked runtimeInterface)
          (.executing caller
            (.sequence .skip
              (.call none
                (.variable identifier
                  (ConstructorSetterClight.setterFunctionType
                    ConstructorSetter.identifiers
                    (ScalarSetHeaderClight.clightValueType type)))
                arguments))
            continuation callerLocals callerTemps memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        assigned.PreservesExistingBlocks finalMemory :=
  Runtime.scalarSetCall_steps checked runtimeInterface emittedProgram
    rfl (scalarSetMember resolved) localAbsent argumentEvaluation valid fit
    canonical assignment

/--
In `checked`, the call `lean_ctor_set_usize(o, i, v)`, after the empty
statement that precedes it, runs from the caller's statement to the caller's
next statement with the caller's locals and temporaries, when the caller has no
local at `lean_ctor_set_usize`, the arguments evaluate to `o = (block, 0)`,
`constructorNaturalValue i` and `v`, `block` is valid, `i < 2 ^ 32`, `v` is a
canonical 64-bit integer and the `size_t` assignment at word `i` of the
constructor fields on the caller's memory gives `assigned`; the final memory
preserves every block of `assigned`.
-/
theorem usizeSetCall_steps
    (runtimeInterface : Runtime.Interface)
    {caller : Clight.Function}
    {callerLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtimeInterface)}
    {callerTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtimeInterface)}
    (localAbsent : callerLocals ConstructorSetter.identifiers.usizeSet = none)
    {memory assigned : Memory.State}
    {block : Block}
    {index : Nat}
    {value : Value}
    {arguments : List Clight.Expr}
    (argumentEvaluation :
      ClightSemantics.EvalExprList (clightModel checked runtimeInterface)
        callerLocals callerTemps memory arguments
        [ProjectionHeaderClight.objectPointerType
            ConstructorSetter.identifiers.projection,
          ProjectionHeaderClight.uint32Type,
          ProjectionHeaderClight.uint64Type]
        [.pointer block Offset.zero, constructorNaturalValue index, value])
    (valid : memory.validBlock block)
    (fit : index < UInt32.size)
    (canonical : Scalar.CanonicalFor ProjectionHeaderClight.uint64Type value)
    (assignment :
      Memory.assign checked.composites
        (InitializationHeaderClight.sizeType LP64ClightContext.context)
        memory block (Layout.constructorObjectFieldOffset index) .full value
        assigned) :
    ∃ traces finalMemory,
      (∀ continuation :
          ClightSemantics.Continuation (clightModel checked runtimeInterface),
        ClightSemantics.Steps (clightModel checked runtimeInterface)
          (Laws.Clight1FunctionEntry checked runtimeInterface)
          (.executing caller
            (.sequence .skip
              (.call none
                (.variable ConstructorSetter.identifiers.usizeSet
                  (ConstructorSetterClight.setterFunctionType
                    ConstructorSetter.identifiers
                    ProjectionHeaderClight.uint64Type))
                arguments))
            continuation callerLocals callerTemps memory)
          traces
          (.executing caller .skip continuation callerLocals callerTemps
            finalMemory)) ∧
        assigned.PreservesExistingBlocks finalMemory :=
  Runtime.usizeSetCall_steps checked runtimeInterface emittedProgram
    rfl usizeSetMember localAbsent argumentEvaluation valid fit canonical
    assignment

end LeanCodegen.EndToEnd.MkPair32.Setters
