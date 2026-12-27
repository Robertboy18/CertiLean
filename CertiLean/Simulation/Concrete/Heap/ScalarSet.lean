/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Framed
public import CertiLean.Simulation.Concrete.Data.ScalarSetInternal

/-!
# Framed scalar and `size_t` field setters

The writable simulations of `Data/ScalarSet.lean` (`WritableLocatedRecursiveWith`) take the
premise `ScalarAreaWritable world sourceState memory target`: when the local `target` reads a
constructor object, every aligned access inside the `size_t` and scalar area of the object's block
is writable. At a root frame `some ⟨reserved, rootMemory, returnType⟩` they carry the memory frame
of a callee, as the framed simulations of `Call/Framed.lean` (`FramedLocatedRecursive`) do. This
module proves the constructor step and the setter chain in that form.

* `WritableFramedLocatedRecursive … target code`: `WritableLocatedRecursiveWith` at that root
  frame without the scalar readback, that is `FramedLocatedRecursive … code` with the entry
  premise `ScalarAreaWritable world sourceState targetMemory target`;
  `WritableFramedLocatedRecursive.of_framed` starts a chain from a framed simulation. The setter
  steps are the frame-generic `LocatedEntryRelation.scalarSetRecursive`, `.usizeSetRecursive`
  (`Data/ScalarSet.lean`), `.scalarSetInternalRecursive` and `.usizeSetInternalRecursive`
  (`Data/ScalarSetInternal.lean`).
* `LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive`:
  `let x := ctor info arguments; next`, for a constructor with at least one field and under any
  runtime that includes the constructor layer, extends a writable framed simulation for `x` of
  `next` to a framed simulation of the `let`: the step `exists_referenceConstructorStep` of
  `Data/Ctor.lean` leaves the new object's `size_t` and scalar area writable and keeps the
  reserved blocks. With `WritableFramedLocatedRecursive.of_framed` it gives the framed
  constructor step of `Call/Framed.lean` (`referenceConstructorLetFramedRecursive`).
* A framed simulation of `tail` extends to a writable framed simulation of a chain of `sset`
  and `uset` on one local followed by `tail`, along the setter routes of the runtime header
  (`ScalarSetters`, external or Clight1): `ScalarSetChain.writableRecursive`
  (`Data/ScalarSetInternal.lean`) at the frame of `WritableFramedLocatedRecursive.of_framed`;
  after a constructor `let` for that local it gives the framed simulation of the constructor
  followed by its setters.
* `LocatedEntryRelation.referenceConstructorLetStripFramedRecursive`: the two
  composed, so a framed simulation of the code after the front setter chain
  (`ScalarSetChain.strip x code`) gives one of `let x := ctor info arguments; code`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain

/--
`WritableFramedLocatedRecursive … reserved rootMemory returnType … target code` is
`WritableLocatedRecursiveWith` at the root frame `some ⟨reserved, rootMemory, returnType⟩` and
`readback := false`: `FramedLocatedRecursive … reserved rootMemory returnType … code` with the
further entry premise `ScalarAreaWritable world sourceState targetMemory target` (when the local
`target` reads a constructor object, its `size_t` and scalar area is writable in the entry memory)
and the vacuous readback premise `false = true → …`.
-/
abbrev WritableFramedLocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (target : FVarId)
    (code : Code .impure) : Prop :=
  WritableLocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) false program runtime
    primitives projectionIds directContext lowered functionContinuation executionContinuation
    targetLocals rootAllocation sourceJoins sourceResult target code

/-- A framed simulation of `code` is a writable one for every local `target`: it ignores the
`ScalarAreaWritable` premise. -/
theorem WritableFramedLocatedRecursive.of_framed
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (target : FVarId)
    (recursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins sourceResult code) :
    WritableFramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult target code :=
  LocatedRecursiveWith.append_entryPremises
    [fun allocation sourceState targetMemory =>
      false = true →
        EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory,
      fun allocation sourceState targetMemory =>
        ScalarAreaWritable allocation sourceState targetMemory target] @recursive

namespace LocatedEntryRelation

/-- The writable framed constructor step at the fixed runtime of the constructor edge. -/
private theorem referenceConstructorLetWritableFramedRecursive_extend
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program
          (ConstructorRuntimeLayer.extend base program projectionIds))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      WritableFramedLocatedRecursive program
        (ConstructorRuntimeLayer.extend base program projectionIds)
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation reserved rootMemory returnType sourceJoins
        sourceResult declaration.fvarId next) :
    FramedLocatedRecursive program
      (ConstructorRuntimeLayer.extend base program projectionIds)
      primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation reserved rootMemory returnType sourceJoins
      sourceResult (.let declaration next) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped rootExtension rootFrame sourceExecution
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨_, _, _, _, childLocated, allocationExtension, childTyped, childWritable, -,
      preservation, extend⟩ :=
    exists_referenceConstructorStep (executionContinuation := executionContinuation)
      environment setterHeader valueShape reference located sourceTyped valueStep
  have targetNext_eq : targetMemory.nextBlock = allocation.targetNext :=
    located.entry.invariant.state.runtime.targetNext_eq
  have older :
      ∀ block, reserved block →
        targetMemory.validBlock block ∧ block ≠ allocation.targetNext := by
    intro block member
    have valid := rootFrame.validBlock (reservedValid block member)
    refine ⟨valid, fun equal => ?_⟩
    unfold Memory.State.validBlock at valid
    rw [equal, ← targetNext_eq] at valid
    exact Nat.lt_irrefl _ valid
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated nofun
      childWritable childTyped (rootExtension.trans allocationExtension)
      (rootFrame.trans (preservation reserved older localsUnreserved)) nextExecution
  exact extend child

/--
A `let x := ctor info arguments` of a constructor with at least one field extends a writable
framed simulation for `x` of its continuation code (`WritableFramedLocatedRecursive` for `x`) to a
framed simulation of the `let` (`FramedLocatedRecursive`), under the same execution continuation
and frame, for any runtime that includes the constructor layer. The step
(`exists_referenceConstructorStep`) allocates the object with `lean_alloc_ctor`, which keeps
every block valid before the call, and stores every object argument with `lean_ctor_set` into the
new object block at the target frontier, which is not reserved; afterwards the object's `size_t`
and scalar area is writable, so a chain of `sset` and `uset` on `x` (`scalarSetRecursive`,
`usizeSetRecursive`) can follow. `checkedProgramInput`, `directContext_eq` and
`functionNames` identify the checked program, the function's compiler context and its emitted
names, as in `ReferenceConstructorProgramEnvironment`.
-/
theorem referenceConstructorLetWritableFramedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      WritableFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult declaration.fvarId next) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (.let declaration next) := by
  have runtime_eq := ConstructorRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals functionNames
    nextRecursive
  exact
    referenceConstructorLetWritableFramedRecursive_extend
      (certified := certified)
      ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader
      valueShape reference nextRecursive

end LocatedEntryRelation

/--
A `let x := ctor info arguments; code` of a constructor with at least one field has a framed
simulation when the code after the front chain of scalar setters on `x`,
`ScalarSetChain.strip x code`, has one, under the same execution continuation and frame, for
any runtime that includes the constructor and scalar-setter layers: the constructor step is
`LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive`, and the
setters run along the routes `setters` of the runtime header
(`ScalarSetChain.writableRecursive` on `ScalarSetChain.strip_chain x code`).
`objectSetHeader` is the `lean_ctor_set` premise of the constructor step; `environment` and
`littleEndian` are the premises of the setter steps.
-/
theorem LocatedEntryRelation.referenceConstructorLetStripFramedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure}
    {code : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (tailRecursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        returnType sourceJoins sourceResult (ScalarSetChain.strip declaration.fvarId code)) :
    FramedLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (.let declaration code) :=
  LocatedEntryRelation.referenceConstructorLetWritableFramedRecursive
    constructorIncludes environment.checkedProgramInput environment.directContext_eq
    environment.functionNames objectSetHeader valueShape reference
    (ScalarSetChain.writableRecursive setterIncludes environment setters littleEndian
      (ScalarSetChain.strip_chain declaration.fvarId code)
      (WritableFramedLocatedRecursive.of_framed _ tailRecursive))

end CertiLean.CompCert.V318.Concrete.Runtime
