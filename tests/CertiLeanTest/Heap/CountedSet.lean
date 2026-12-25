/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Counted.Set
import CertiLean.Simulation.Concrete.Body.Shaped

/-!
# Counted bodies with constructor allocation, boxing, setters and `inc`/`dec`

`mixedBody declaration … next` is

```
let x := ctor info arguments;  -- lean_alloc_ctor + lean_ctor_set
sset x[w, k] : t := v;         -- lean_ctor_set_<t>
uset x[i] := u;                -- lean_ctor_set_usize
inc x;                         -- lean_inc / lean_inc_ref
dec x;                         -- lean_dec_ref
next
```

* `mixedBody_counted`: with the setters as external functions of the scalar-setter runtime layer,
  a counted framed simulation of `next` at `headroom` extends to one of `mixedBody` at
  `headroom + 1` and the fact `HeapInvariant shapes ∧ CountsAbove (fun _ => 0)`
  (`countedReferenceConstructorLetRecursive`, `countedFramedScalarSetRecursive`,
  `countedFramedUSizeSetRecursive`, `countedIncRecursive`, `framedDecHeapRecursive`).
* `mixedBody_countedInternal`: the same with the setters defined as Clight1 functions by the
  runtime header (`countedFramedScalarSetInternalRecursive`,
  `countedFramedUSizeSetInternalRecursive`).
* `mkPairBody_counted`: the body of `mkPair (x : UInt32) : UInt32 × UInt32 := (x, x)` as Lean
  4.35 emits it (two `lean_box_uint32`, a constructor and the return) returns with `CountsReady`
  and the heap-shape invariant (`countedBoxLetRecursive`, `countedReferenceConstructorLetRecursive`,
  `countedReturnRecursive`).
* With `CountsAbove.zero`, `LocatedRoot.body_of_heapBoundary` turns either of the first two
  results into an exact generated-body certificate for every source execution of `mixedBody`
  from the `HeapBoundary` at the root.

The heap at the entry is arbitrary: every object other than the new constructor is unrelated
data, covered by `CountsReady` at the entry. Through the body the new object's count is tracked
by `LocalCount x 1` after the constructor and the setters, then by `CountsAbove (raisedFloor x)`
after the increment, which gives the decrement its premise `0 < raisedFloor x x`. Each result is
a compiler IR → C refinement operational refinement.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.CountedSet

/-- `let x := ctor info arguments; sset x[w, k] : t := v; uset x[i] := u; inc x; dec x; next`,
with `x` the destination of `declaration`. -/
def mixedBody (declaration : LetDecl .impure) (wordIndex offset : Nat) (valueId : FVarId)
    (type : Expr) (index : Nat) (sizeId : FVarId) (check : Bool) (next : Code .impure) :
    Code .impure :=
  .let declaration
    (.sset declaration.fvarId wordIndex offset valueId type
      (.uset declaration.fvarId index sizeId
        (.inc declaration.fvarId 1 check false
          (.dec declaration.fvarId 1 false false none next))))

/-- The floor after `inc x`: `1` at `x` and `0` at every other local. -/
def raisedFloor (objectId : FVarId) : FVarId → Nat :=
  fun fvarId => if fvarId.name = objectId.name then 1 else 0

/-- `raisedFloor x` is `1` at `x`. -/
theorem raisedFloor_self (objectId : FVarId) : raisedFloor objectId objectId = 1 := by
  simp [raisedFloor]

/-- `raisedFloor x` is `0` at every other local. -/
theorem raisedFloor_other {objectId fvarId : FVarId} (other : fvarId ≠ objectId) :
    raisedFloor objectId fvarId = 0 := by
  have names : fvarId.name ≠ objectId.name := fun equal =>
    other (by cases fvarId; cases objectId; simp_all)
  simp [raisedFloor, names]

/-- The increment of `x`, whose count is `1`, raises the floor of `x` to `1`, keeping the source
shapes. -/
theorem increment_fact {shapes : ShapeContext} {objectId : FVarId} {check : Bool}
    {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : HeapInvariant shapes source ∧ LocalCount objectId 1 source)
    (read : source.read objectId = some value)
    (step : CertiLean.Runtime.Increment value 1 check false source later) :
    HeapInvariant shapes later ∧ CountsAbove (raisedFloor objectId) later :=
  ⟨holds.1.step (ShapeStep.increment step),
    holds.2.countsAbove_increment (CountsAbove.zero source) read
      (by rw [raisedFloor_self]; decide)
      (fun _ other => Nat.le_of_eq (raisedFloor_other other)) step (by decide)⟩

/--
**The mixed body with external setters.** For every runtime that includes the constructor,
scalar-setter and reference-count layers, a counted framed simulation of `next` at `headroom`
and the floor `fun y => raisedFloor x y - 1` extends to one of `mixedBody` at `headroom + 1` and
the zero floor, when `x` has no shape claim and the new object's count `1` has room for
`headroom + 1`.
-/
theorem mixedBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (constructorLayer : ConstructorRuntimeLayer.Includes runtime program ids.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes runtime program)
    (refCountLayer : RefCountRuntimeLayer.Includes runtime)
    (environment :
      ErasedLetProgramEnvironment certified program runtime
        functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (ownershipHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (usizeSetHeader :
      USizeSetHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (littleEndian : primitives.byteOrder = .little)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {shapes : ShapeContext} (unclaimed : shapes declaration.fvarId = none)
    {wordIndex offset index : Nat} {valueId sizeId : FVarId} {type : Expr} {check : Bool}
    {next : Code .impure}
    (scalarSetHeader :
      ∀ {fieldType : Correspondence.ScalarFieldType}, fieldType.supported.expr = type →
        ScalarSetHeaderClight.HeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader fieldType)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
    (indexFit : index < UInt32.size)
    {headroom : Nat} (room : 1 + (headroom + 1) < 2 ^ 31)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult headroom
        (fun source =>
          HeapInvariant shapes source ∧
            CountsAbove (fun fvarId => raisedFloor declaration.fvarId fvarId - 1) source)
        next) :
    CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult (headroom + 1)
      (fun source => HeapInvariant shapes source ∧ CountsAbove (fun _ => 0) source)
      (mixedBody declaration wordIndex offset valueId type index sizeId check next) :=
  LocatedEntryRelation.countedReferenceConstructorLetRecursive
    (certified := certified) constructorLayer environment.checkedProgramInput
    environment.directContext_eq environment.functionNames objectSetHeader valueShape reference
    (nextFact := fun source =>
      HeapInvariant shapes source ∧ LocalCount declaration.fvarId 1 source)
    room
    (fun holds evaluation =>
      ⟨heapInvariant_letPreserves_constructor valueShape (.inl unclaimed) _ _ _ holds.1
          evaluation,
        LocalCount.constructorLet valueShape reference evaluation⟩)
    (LocatedEntryRelation.countedFramedScalarSetRecursive setterLayer
      environment littleEndian scalarSetHeader offsetFit aligned
      (nextFact := fun source =>
        HeapInvariant shapes source ∧ LocalCount declaration.fvarId 1 source)
      (fun holds set => ⟨holds.1.step (ShapeStep.scalarSet set), holds.2.scalarSet set⟩)
      (fun holds => holds.2.countedAt)
      (LocatedEntryRelation.countedFramedUSizeSetRecursive setterLayer
        environment usizeSetHeader indexFit
        (nextFact := fun source =>
          HeapInvariant shapes source ∧ LocalCount declaration.fvarId 1 source)
        (fun holds set => ⟨holds.1.step (ShapeStep.usizeSet set), holds.2.usizeSet set⟩)
        (fun holds => holds.2.countedAt)
        (LocatedEntryRelation.countedIncRecursive (certified := certified)
          refCountLayer environment.checkedProgramInput ownershipHeader directTarget
          environment.functionNames (count := 1) (by decide)
          (nextFact := fun source =>
            HeapInvariant shapes source ∧ CountsAbove (raisedFloor declaration.fvarId) source)
          (fun holds read step _ => increment_fact holds read step)
          (LocatedEntryRelation.framedDecHeapRecursive (certified := certified)
            decrementRefinement environment.checkedProgramInput release objectLayout namesNodup
            environment.functionNames (by rw [raisedFloor_self]; decide) nextRecursive))))

/--
**The mixed body with Clight1 setters.** `mixedBody_counted` when the runtime header of the
checked program defines `lean_ctor_set_<t>` and `lean_ctor_set_usize` as Clight1 functions
(`emittedProgram`, `composites_eq`, `setters`, `integer`): the scalar-setter layer is not needed.
-/
theorem mixedBody_countedInternal
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (constructorLayer : ConstructorRuntimeLayer.Includes runtime program ids.projection)
    (refCountLayer : RefCountRuntimeLayer.Includes runtime)
    (environment :
      ErasedLetProgramEnvironment certified program runtime
        functionDeclaration directContext lowered.function)
    (emittedProgram : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Program.GeneratedMainInlineHeader.compositeEnvironment)
    (setters :
      GeneratedMain.DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
        LP64ClightContext.context runtimeHeader Program.GeneratedMainInlineHeader.identifiers
        ConstructorSetter.identifiers)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (ownershipHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (littleEndian : primitives.byteOrder = .little)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {shapes : ShapeContext} (unclaimed : shapes declaration.fvarId = none)
    {wordIndex offset index : Nat} {valueId sizeId : FVarId} {type : Expr} {check : Bool}
    {next : Code .impure}
    (integer :
      ∀ {fieldType : Correspondence.ScalarFieldType}, fieldType.supported.expr = type →
        (GeneratedMain.DataSetterRuntimeHeaderClight.scalarSetIdentifier?
          ConstructorSetter.identifiers fieldType).isSome)
    (offsetFit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
    (indexFit : index < UInt32.size)
    {headroom : Nat} (room : 1 + (headroom + 1) < 2 ^ 31)
    (nextRecursive :
      CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult headroom
        (fun source =>
          HeapInvariant shapes source ∧
            CountsAbove (fun fvarId => raisedFloor declaration.fvarId fvarId - 1) source)
        next) :
    CountedFramedLocatedRecursive program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult (headroom + 1)
      (fun source => HeapInvariant shapes source ∧ CountsAbove (fun _ => 0) source)
      (mixedBody declaration wordIndex offset valueId type index sizeId check next) :=
  LocatedEntryRelation.countedReferenceConstructorLetRecursive
    (certified := certified) constructorLayer environment.checkedProgramInput
    environment.directContext_eq environment.functionNames objectSetHeader valueShape reference
    (nextFact := fun source =>
      HeapInvariant shapes source ∧ LocalCount declaration.fvarId 1 source)
    room
    (fun holds evaluation =>
      ⟨heapInvariant_letPreserves_constructor valueShape (.inl unclaimed) _ _ _ holds.1
          evaluation,
        LocalCount.constructorLet valueShape reference evaluation⟩)
    (LocatedEntryRelation.countedFramedScalarSetInternalRecursive environment
      emittedProgram composites_eq setters littleEndian integer offsetFit aligned
      (nextFact := fun source =>
        HeapInvariant shapes source ∧ LocalCount declaration.fvarId 1 source)
      (fun holds set => ⟨holds.1.step (ShapeStep.scalarSet set), holds.2.scalarSet set⟩)
      (fun holds => holds.2.countedAt)
      (LocatedEntryRelation.countedFramedUSizeSetInternalRecursive environment
        emittedProgram composites_eq setters indexFit
        (nextFact := fun source =>
          HeapInvariant shapes source ∧ LocalCount declaration.fvarId 1 source)
        (fun holds set => ⟨holds.1.step (ShapeStep.usizeSet set), holds.2.usizeSet set⟩)
        (fun holds => holds.2.countedAt)
        (LocatedEntryRelation.countedIncRecursive (certified := certified)
          refCountLayer environment.checkedProgramInput ownershipHeader directTarget
          environment.functionNames (count := 1) (by decide)
          (nextFact := fun source =>
            HeapInvariant shapes source ∧ CountsAbove (raisedFloor declaration.fvarId) source)
          (fun holds read step _ => increment_fact holds read step)
          (LocatedEntryRelation.framedDecHeapRecursive (certified := certified)
            decrementRefinement environment.checkedProgramInput release objectLayout namesNodup
            environment.functionNames (by rw [raisedFloor_self]; decide) nextRecursive))))

/-- `let y := box x; let z := box x; let p := ctor info arguments; return p`, the body of
`mkPair (x : UInt32) : UInt32 × UInt32 := (x, x)` that Lean 4.35 emits as two `lean_box_uint32`
calls, `lean_alloc_ctor(0, 2, 0)` with two `lean_ctor_set`, and `return`. -/
def mkPairBody (firstBox secondBox pairDeclaration : LetDecl .impure) : Code .impure :=
  .let firstBox (.let secondBox (.let pairDeclaration (.return pairDeclaration.fvarId)))

/--
**Two boxes, a constructor and the return.** For every runtime that includes the
specialized-boxing and constructor layers, `mkPairBody` has a counted simulation that returns
(`CountedReturnRecursive`) at `headroom` and the heap-shape invariant, with `CountsReady
headroom` after the return (`countedBoxLetRecursive` twice,
`countedReferenceConstructorLetRecursive`, `countedReturnRecursive`), when the boxed locals'
claims are implied by `live`, the pair has no claim, a count `1` has room for `headroom`, and the
pair has the representation of `returnType`.
-/
theorem mkPairBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (boxingLayer : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorLayer : ConstructorRuntimeLayer.Includes runtime program ids)
    (environment :
      ErasedLetProgramEnvironment certified program runtime
        functionDeclaration directContext lowered.function)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {firstBox secondBox pairDeclaration : LetDecl .impure}
    {firstType secondType : Expr} {firstId secondId : FVarId}
    (firstShape : firstBox.value = .box firstType firstId)
    (secondShape : secondBox.value = .box secondType secondId)
    {info : CtorInfo} {arguments : Array (Arg .impure)}
    (pairShape : pairDeclaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {shapes : ShapeContext}
    (firstClaim : ShapeImplies (some .live) (shapes firstBox.fvarId) = true)
    (secondClaim : ShapeImplies (some .live) (shapes secondBox.fvarId) = true)
    (unclaimed : shapes pairDeclaration.fvarId = none)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType pairDeclaration.fvarId) :
    CountedReturnRecursive program runtime primitives ids directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (HeapInvariant shapes)
      (mkPairBody firstBox secondBox pairDeclaration) :=
  LocatedEntryRelation.countedBoxLetRecursive (certified := certified) boxingLayer
    scalarBoxHeader environment.checkedProgramInput environment.functionNames boxing
    littleEndian firstShape room
    (fun holds evaluation =>
      heapInvariant_letPreserves_box boxing firstShape firstClaim _ _ _ holds evaluation)
    (LocatedEntryRelation.countedBoxLetRecursive (certified := certified) boxingLayer
      scalarBoxHeader environment.checkedProgramInput environment.functionNames boxing
      littleEndian secondShape room
      (fun holds evaluation =>
        heapInvariant_letPreserves_box boxing secondShape secondClaim _ _ _ holds evaluation)
      (LocatedEntryRelation.countedReferenceConstructorLetRecursive (certified := certified)
        constructorLayer environment.checkedProgramInput environment.directContext_eq
        environment.functionNames objectSetHeader pairShape reference room
        (fun holds evaluation =>
          heapInvariant_letPreserves_constructor pairShape (.inl unclaimed) _ _ _ holds
            evaluation)
        (LocatedEntryRelation.countedReturnRecursive pairDeclaration.fvarId ready
          (Nat.le_refl headroom))))

end CertiLeanTest.Heap.CountedSet
