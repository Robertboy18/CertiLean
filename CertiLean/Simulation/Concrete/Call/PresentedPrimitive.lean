/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Call.ErasedExtern
import CertiLean.Source.Claim.ArrayCall
import CertiLean.Source.Claim.NatCall
import CertiLean.Source.Claim.ExactCall
import CertiLean.Source.Claim.ByteArrayRead

/-!
# A framed primitive at its checked extern presentation

A `PresentedPrimitiveCall` certifies one actual `ErasedExternCallLet`. Its call run uses that
call's function definition, parameter types and dropped-parameter presentation. It preserves
any invariant stable under world extension and preservation of existing blocks. It does not
change the ordinary module function map or the presentation of undeclared primitive entries.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The semantic certificate of an erased-argument primitive call. The table exclusions recover
its primitive step from a closed call; the framed run is for the checked target itself. -/
structure PresentedPrimitiveCall
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) {context : Direct.Context}
    {caller : Clight.Function} {declaration : LetDecl .impure}
    (call : ErasedExternCallLet program context caller declaration) : Prop where
  notArray : ∀ op : Source.Model.ArrayOp, op.name ≠ call.name
  notNat : ∀ op : Source.Model.NatCallOp, op.name ≠ call.name
  notExact : ∀ op : Source.Model.ExactOp, op.name ≠ call.name
  notByte : ∀ op : Source.Model.ByteArrayOp, op.name ≠ call.name
  resultTyped : ∀ arguments state finalState result,
    primitives.call call.name arguments state finalState result →
      GeneratedValueType result declaration.type
  runs : ∀ (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop),
    (∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory) →
    ∀ arguments state finalState result,
      typedCalls P primitives.call call.name arguments state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          FundefCallRunAt good program runtime projectionIds call.fundef call.parameterTypes
            (ModuleResultTyped P call.name)
            (presentEntries DroppedParameter call.parameters arguments) state finalState result

namespace PresentedPrimitiveCall

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {context : Direct.Context}
  {caller : Clight.Function} {declaration : LetDecl .impure}
  {call : ErasedExternCallLet program context caller declaration}

/-- A name outside the module and all three added call tables still executes its primitive. -/
theorem sourceStep (semantic : PresentedPrimitiveCall (runtime := runtime) projectionIds P
    primitives call) (outside : ∀ d ∈ P, d.name ≠ call.name)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : Source.closedCall (rt := CertiLean.Runtime.model primitives) P
      (primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).call
      Source.Model.enter Source.Model.leave call.name arguments state finalState result) :
    primitives.call call.name arguments state finalState result := by
  exact Source.prim_of_closedCall_outside outside
    (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ArrayOp.table)
      outside semantic.notArray
      (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.NatCallOp.table)
        outside semantic.notNat
        (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
          outside semantic.notExact step)))

/-- A name outside the module and all four added call tables, the reads of a byte array among
them, still executes its primitive. -/
theorem sourceStepBytes (semantic : PresentedPrimitiveCall (runtime := runtime) projectionIds P
    primitives call) (outside : ∀ d ∈ P, d.name ≠ call.name)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : Source.closedCall (rt := CertiLean.Runtime.model primitives) P
      ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
        Source.Model.ByteArrayOp.table).call
      Source.Model.enter Source.Model.leave call.name arguments state finalState result) :
    primitives.call call.name arguments state finalState result :=
  semantic.sourceStep outside
    (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ByteArrayOp.table)
      outside semantic.notByte step)

/-- Restricting primitive calls preserves the certificate, without changing its presentation. -/
theorem mono (semantic : PresentedPrimitiveCall (runtime := runtime) projectionIds P
    primitives call)
    {calls : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (sourceSteps : ∀ arguments state finalState result,
      calls call.name arguments state finalState result →
        primitives.call call.name arguments state finalState result) :
    PresentedPrimitiveCall (runtime := runtime) projectionIds P
      { primitives with call := calls } call where
  notArray := semantic.notArray
  notNat := semantic.notNat
  notExact := semantic.notExact
  notByte := semantic.notByte
  resultTyped := fun _ _ _ _ step => semantic.resultTyped _ _ _ _ (sourceSteps _ _ _ _ step)
  runs := fun good keeps _ _ _ _ typed =>
    semantic.runs good keeps _ _ _ _ ⟨typed.1, sourceSteps _ _ _ _ typed.2⟩

end PresentedPrimitiveCall
end CertiLean.CompCert.V318.Concrete.Runtime
