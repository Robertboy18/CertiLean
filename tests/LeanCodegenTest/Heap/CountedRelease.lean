/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Heap.CountedRelease
import LeanCodegen.Simulation.Concrete.Heap.CountedSet

/-!
# Counted bodies with a final or non-final `lean_dec_ref` or `lean_dec`

`releaseReturnBody x y` is `dec x; return y`, the tail of `roundTrip (x : UInt32) : UInt32 :=
field (mkPair x)` as Lean 4.35 emits it (`lean_dec_ref(x_9); return x_10;`, checked with
`record_codegen` in `LeanCodegenTest.Heap.RoundTrip`).

* `releaseReturnBody_counted`: at every state where `x` reads a constructor of single-threaded
  count 1 whose object fields are tagged (`TaggedCell x`, the pair of two `lean_box_uint32`
  results on a 64-bit target), the body returns with `CountsReady` at the entry headroom, with
  no floor on the count of `x` (`countedDecReleaseRecursive`, `countedReturnRecursive`).
* `checkedReleaseReturnBody_counted`: the same for `lean_dec(x); return y`
  (`countedCheckedDecReleaseRecursive`).
* `pairReleaseBody_counted`: two `UInt32` boxes, a constructor of the two boxes, `lean_dec_ref`
  of the constructor and the return, from every entry with `CountsReady`, with no other fact and
  no floor: the final `dec` frees the constructor the body allocated (`countedBoxLetRecursive`,
  `countedReferenceConstructorLetRecursive`, `countedDecReleaseRecursive`).
* `releaseReturnBody_shared`, `checkedReleaseReturnBody_shared`: the same two bodies from every
  state where `x` reads, if a heap object, one of single-threaded count above 1 (`SharedCell x`),
  with no floor (`countedDecSharedRecursive`, `countedCheckedDecSharedRecursive`).
* `not_cascade_of_closureCell`: a final `dec x` of a closure has no counted step, since the
  release premise of both steps asks for a constructor.

The counted results are level (1) operational refinements.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

namespace LeanCodegenTest.Heap.CountedRelease

/-- `dec x 1 false false none; return y`. -/
def releaseReturnBody (objectId resultId : FVarId) : Code .impure :=
  .dec objectId 1 false false none (.return resultId)

/-- `x` reads, if a heap object, a constructor of single-threaded count 1 whose object fields
are tagged. -/
def TaggedCell (objectId : FVarId) (source : LeanCodegen.Runtime.State) : Prop :=
  ∀ address, source.read objectId = some (.heap address) →
    ∃ object objectFields usizeFields scalarBytes,
      source.heap address = some object ∧
        object.header.references = .singleThreaded 1 ∧
        object.payload = .constructor objectFields usizeFields scalarBytes ∧
        ∀ field ∈ objectFields, ∃ payload, field = .tagged payload

/--
`releaseReturnBody x y` returns with `CountsReady headroom` from every state with
`TaggedCell x` (`countedDecReleaseRecursive`, `countedReturnRecursive`), when `y` has the
representation of `returnType`, on a runtime that includes the reference-count layer.
-/
theorem releaseReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (TaggedCell objectId)
      (releaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedDecReleaseRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release includes
    objectLayout namesNodup functionNames
    (fun holds read => by
      obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, tagged⟩ :=
        holds _ read
      exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
        LeanCodegen.Runtime.KeptFields.of_tagged tagged⟩)
    (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- `dec x 1 true false none; return y`, emitted as `lean_dec(x); return y;`. -/
def checkedReleaseReturnBody (objectId resultId : FVarId) : Code .impure :=
  .dec objectId 1 true false none (.return resultId)

/--
`checkedReleaseReturnBody x y` returns with `CountsReady headroom` from every state with
`TaggedCell x`, where `x` may also be tagged (`countedCheckedDecReleaseRecursive`,
`countedReturnRecursive`), when `y` has the representation of `returnType`, on a runtime that
includes the adapted `lean_is_scalar` and the reference-count layer.
-/
theorem checkedReleaseReturnBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes (IsScalarRuntimeLayer.extend base))
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom headroom
      (TaggedCell objectId) (checkedReleaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedCheckedDecReleaseRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release includes
    objectLayout namesNodup functionNames
    (fun holds read => by
      obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload, tagged⟩ :=
        holds _ read
      exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
        LeanCodegen.Runtime.KeptFields.of_tagged tagged⟩)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- `x` reads, if a heap object, one of single-threaded count above 1. -/
def SharedCell (objectId : FVarId) (source : LeanCodegen.Runtime.State) : Prop :=
  ∀ address, source.read objectId = some (.heap address) →
    ∃ object references,
      source.heap address = some object ∧
        object.header.references = .singleThreaded references ∧ 1 < references

/--
`releaseReturnBody x y` returns with `CountsReady headroom` from every state with
`SharedCell x`, with no floor (`countedDecSharedRecursive`, `countedReturnRecursive`), when `y`
has the representation of `returnType`: the `lean_dec_ref` takes its non-final path.
-/
theorem releaseReturnBody_shared
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (SharedCell objectId)
      (releaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedDecSharedRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release objectLayout
    namesNodup functionNames (fun holds read => holds _ read) (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/--
`checkedReleaseReturnBody x y` returns with `CountsReady headroom` from every state with
`SharedCell x`, where `x` may also be tagged, with no floor (`countedCheckedDecSharedRecursive`,
`countedReturnRecursive`), when `y` has the representation of `returnType`, on a runtime that
includes the adapted `lean_is_scalar`.
-/
theorem checkedReleaseReturnBody_shared
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program (IsScalarRuntimeLayer.extend base) primitives ids.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult headroom headroom
      (SharedCell objectId) (checkedReleaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedCheckedDecSharedRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release objectLayout
    namesNodup functionNames (fun holds read => holds _ read) (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- `x` reads a closure object. -/
def ClosureCell (objectId : FVarId) (source : LeanCodegen.Runtime.State) : Prop :=
  ∃ address object function arity fixedArgs,
    source.read objectId = some (.heap address) ∧ source.heap address = some object ∧
      object.payload = .closure function arity fixedArgs

/--
At every fact that admits a state where `x` reads a closure, the `cascade` premise of
`countedDecReleaseRecursive` and `countedCheckedDecReleaseRecursive` fails: the final `dec x` of a
closure has no counted step. The same holds for every object kind other than a constructor, since
the premise asks for the payload `.constructor`.
-/
theorem not_cascade_of_closureCell {objectId : FVarId}
    {fact : LeanCodegen.Runtime.State → Prop} {source : LeanCodegen.Runtime.State}
    (holds : fact source) (closure : ClosureCell objectId source) :
    ¬ ∀ {source : LeanCodegen.Runtime.State} {address : SourceAddress},
        fact source → source.read objectId = some (.heap address) →
          ∃ object objectFields usizeFields scalarBytes,
            source.heap address = some object ∧
              object.header.references = .singleThreaded 1 ∧
              object.payload = .constructor objectFields usizeFields scalarBytes ∧
              LeanCodegen.Runtime.KeptFields source objectFields := by
  intro cascade
  obtain ⟨address, object, function, arity, fixedArgs, read, lookup, payload⟩ := closure
  obtain ⟨found, objectFields, usizeFields, scalarBytes, foundLookup, _, foundPayload, _⟩ :=
    cascade holds read
  rw [lookup] at foundLookup
  cases foundLookup
  rw [payload] at foundPayload
  cases foundPayload

/-- `let a := box x; let b := box y; let p := ctor info [a, b]; dec p; return z`: the boxes and
the constructor of `mkPairBody` followed by the final `lean_dec_ref` and the return of
`releaseReturnBody`, in one body. -/
def pairReleaseBody (firstBox secondBox pairDeclaration : LetDecl .impure) (resultId : FVarId) :
    Code .impure :=
  .let firstBox (.let secondBox (.let pairDeclaration
    (.dec pairDeclaration.fvarId 1 false false none (.return resultId))))

/-- `x` reads a tagged value. -/
def TaggedLocal (fvarId : FVarId) (source : LeanCodegen.Runtime.State) : Prop :=
  ∃ payload, source.read fvarId = some (.tagged payload)

/-- A `UInt32` box keeps the state and returns a tagged value. -/
theorem box_uint32_tagged {primitives : LeanCodegen.Runtime.Primitives}
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives) {declaration : LetDecl .impure}
    {valueId : FVarId} (valueShape : declaration.value = .box ImpureType.uint32 valueId)
    {state evaluatedState : LeanCodegen.Runtime.State} {value : LeanCodegen.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∃ payload, value = .tagged payload := by
  rw [valueShape] at evaluation
  obtain ⟨_, -, boxed⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp evaluation
  generalize typeEq : ImpureType.uint32 = type at boxed
  cases boxing.box _ _ _ _ _ boxed <;>
    first
    | exact ⟨rfl, _, rfl⟩
    | simp [ImpureType.uint32, ImpureType.uint64, ImpureType.usize, ImpureType.float,
        ImpureType.float32] at typeEq

/-- After `let p := ctor info [a, b]` of a constructor with an object, `usize` or scalar field from
a state where `a` and `b` read tagged values, `p` reads a constructor of single-threaded count 1
whose object fields are tagged. -/
theorem taggedCell_of_constructor {primitives : LeanCodegen.Runtime.Primitives}
    {declaration : LetDecl .impure} {info : CtorInfo} {firstId secondId : FVarId}
    (valueShape : declaration.value = .ctor info #[.fvar firstId, .fvar secondId])
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {state evaluatedState : LeanCodegen.Runtime.State} {value : LeanCodegen.Runtime.Value}
    (first : TaggedLocal firstId state) (second : TaggedLocal secondId state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    TaggedCell declaration.fvarId
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rw [valueShape] at evaluation
  obtain ⟨values, arguments, allocation⟩ :=
    (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  obtain ⟨firstPayload, firstRead⟩ := first
  obtain ⟨secondPayload, secondRead⟩ := second
  change EvalArgs _ _ [.fvar firstId, .fvar secondId] values at arguments
  rcases arguments with _ | ⟨(_ | firstValue), _ | ⟨(_ | secondValue), _ | _⟩⟩
  change LeanCodegen.Runtime.State.read state firstId = _ at firstValue
  change LeanCodegen.Runtime.State.read state secondId = _ at secondValue
  rw [firstRead] at firstValue
  rw [secondRead] at secondValue
  cases firstValue
  cases secondValue
  replace allocation :=
    LeanCodegen.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  simp only [LeanCodegen.Runtime.State.allocateConstructor, LeanCodegen.Runtime.State.allocate,
    Prod.mk.injEq] at allocation
  obtain ⟨rfl, rfl⟩ := allocation
  intro address read
  simp only [Runtime.model, LeanCodegen.Runtime.State.write, LeanCodegen.Runtime.State.read,
    ↓reduceIte, Option.some.injEq, LeanCodegen.Runtime.Value.heap.injEq] at read
  subst read
  refine ⟨_, _, _, _, LeanCodegen.Runtime.Heap.insert_self _ _ _, rfl, rfl, ?_⟩
  intro field member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, rfl⟩
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, rfl⟩
  cases member

/--
**A pair built and released in one body.** For every runtime that includes the
specialized-boxing, constructor and reference-count layers, `pairReleaseBody` (two `UInt32`
boxes, a constructor of the two boxes, `lean_dec_ref` of the constructor and the return) has a
counted simulation that returns (`CountedReturnRecursive`) from every entry with `CountsReady
headroom`, with no other fact and no floor, to `CountsReady headroom` after the return
(`countedBoxLetRecursive` twice, `countedReferenceConstructorLetRecursive`,
`countedDecReleaseRecursive`, `countedReturnRecursive`). The final `dec` frees the new
constructor, whose count is `1` and whose fields are tagged (`taggedCell_of_constructor`); the
boxes have distinct names, a count `1` has room for `headroom`, and `z` has the representation of
`returnType`.
-/
theorem pairReleaseBody_counted
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (boxingLayer : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructorLayer : ConstructorRuntimeLayer.Includes runtime program ids.projection)
    (referenceLayer : RefCountRuntimeLayer.Includes runtime)
    (environment :
      ErasedLetProgramEnvironment certified program runtime
        functionDeclaration directContext lowered.function)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (boxing : LeanCodegen.Runtime.BoxingRefinement primitives)
    (decrementRefinement : LeanCodegen.Runtime.DecrementRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {firstBox secondBox pairDeclaration : LetDecl .impure} {firstId secondId resultId : FVarId}
    (firstShape : firstBox.value = .box ImpureType.uint32 firstId)
    (secondShape : secondBox.value = .box ImpureType.uint32 secondId)
    (distinct : firstBox.fvarId.name ≠ secondBox.fvarId.name)
    {info : CtorInfo}
    (pairShape :
      pairDeclaration.value = .ctor info #[.fvar firstBox.fvarId, .fvar secondBox.fvarId])
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (fun _ => True)
      (pairReleaseBody firstBox secondBox pairDeclaration resultId) :=
  LocatedEntryRelation.countedBoxLetRecursive (certified := certified)
    (nextFact := TaggedLocal firstBox.fvarId) boxingLayer scalarBoxHeader
    environment.checkedProgramInput environment.functionNames boxing littleEndian firstShape room
    (fun _ evaluation => by
      obtain ⟨_, payload, rfl⟩ := box_uint32_tagged boxing firstShape evaluation
      exact ⟨payload, by simp [Runtime.model, LeanCodegen.Runtime.State.write,
        LeanCodegen.Runtime.State.read]⟩)
    (LocatedEntryRelation.countedBoxLetRecursive (certified := certified)
      (nextFact := fun state =>
        TaggedLocal firstBox.fvarId state ∧ TaggedLocal secondBox.fvarId state)
      boxingLayer scalarBoxHeader environment.checkedProgramInput environment.functionNames
      boxing littleEndian secondShape room
      (fun first evaluation => by
        obtain ⟨rfl, payload, rfl⟩ := box_uint32_tagged boxing secondShape evaluation
        obtain ⟨firstPayload, firstRead⟩ := first
        exact ⟨⟨firstPayload, by
            rw [← firstRead]
            exact LeanCodegen.Runtime.State.read_write_of_name_ne _ _ _ _ distinct⟩,
          payload, by simp [Runtime.model, LeanCodegen.Runtime.State.write,
            LeanCodegen.Runtime.State.read]⟩)
      (LocatedEntryRelation.countedReferenceConstructorLetRecursive (certified := certified)
        (nextFact := TaggedCell pairDeclaration.fvarId)
        constructorLayer environment.checkedProgramInput environment.directContext_eq
        environment.functionNames objectSetHeader pairShape reference room
        (fun tagged evaluation =>
          taggedCell_of_constructor pairShape reference tagged.1 tagged.2 evaluation)
        (LocatedEntryRelation.countedDecReleaseRecursive (certified := certified)
          (nextFact := fun _ => True) decrementRefinement environment.checkedProgramInput
          release referenceLayer objectLayout namesNodup environment.functionNames
          (fun holds read => by
            obtain ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
              tagged⟩ := holds _ read
            exact ⟨object, objectFields, usizeFields, scalarBytes, lookup, single, payload,
              LeanCodegen.Runtime.KeptFields.of_tagged tagged⟩)
          (fun _ _ _ => trivial)
          (LocatedEntryRelation.countedReturnRecursive resultId ready
            (Nat.le_refl headroom)))))

end LeanCodegenTest.Heap.CountedRelease

#print axioms LeanCodegenTest.Heap.CountedRelease.releaseReturnBody_counted
#print axioms LeanCodegenTest.Heap.CountedRelease.checkedReleaseReturnBody_counted
#print axioms LeanCodegenTest.Heap.CountedRelease.not_cascade_of_closureCell
#print axioms LeanCodegenTest.Heap.CountedRelease.box_uint32_tagged
#print axioms LeanCodegenTest.Heap.CountedRelease.taggedCell_of_constructor
#print axioms LeanCodegenTest.Heap.CountedRelease.pairReleaseBody_counted
#print axioms LeanCodegenTest.Heap.CountedRelease.releaseReturnBody_shared
#print axioms LeanCodegenTest.Heap.CountedRelease.checkedReleaseReturnBody_shared
