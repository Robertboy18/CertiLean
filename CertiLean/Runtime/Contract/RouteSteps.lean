/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.RouteKeeps
import CertiLean.Simulation.Concrete.Heap.CountedPap

/-!
# The tie of a counted body at the steps of the constructors and the partial applications

The steps of the simulation carry a further entry premise `extra` and ask that it survives the step
of their node (`extraTransport`). This file proves those premises for every tie with the step law
of the route (`KeepsRouteStep`), at both values of `scalars`:

* `KeepsRouteStep.objectSet`: an `oset` (`countedObjectSetRecursive`,
  `countedErasedObjectSetRecursive`). The store keeps the scalar area of the object, so it needs
  nothing at `scalars = true`.
* `KeepsRouteStep.setTag`: a `setTag` (`countedSetTagRecursive`), likewise.
* `KeepsRouteStep.constructorLet`: a `let` of a constructor
  (`countedReferenceConstructorLetRecursiveScalar`). The new object has a related scalar area when
  it has no `size_t` field and fewer than eight scalar bytes: the area is then in the last word of
  its block, which the allocation writes. The theorem asks for that at `scalars = true` only.
* `KeepsClosureAllocation.papLet`: a partial application (`countedPapLetRecursiveWith`). It gives
  what the allocation of a closure asks for (`FreshClosure`): the block of the new closure from the
  closures of the heap, and fewer than `2 ^ 16` fixed arguments from the arity of its callee.

The setters of scalar and `size_t` fields need no such theorem: their steps take
`KeepsScalarStoreExtend`, which is `KeepsRouteStep.scalarStore`.

All results hold for every program, world, memory and tie with the laws.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace KeepsRouteStep

variable {scalars : Bool} {projectionIds : ProjectionHeaderClight.Identifiers}
  {code : Name → Value} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  (keeps : KeepsRouteStep scalars projectionIds code good)

/-! ## The stores into a constructor object -/

section Store

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {allocation : BlockAllocation} {source later : CertiLean.Runtime.State}
  {memory assigned : Memory.State} {address : SourceAddress} {composites : CompositeEnvironment}
  (relation : AllocationStateRelation ids reserved allocation source memory)

include keeps relation

/-- **The tie survives the store of an object field**: a source `ObjectSet` with the assignment of
the target value to the field in the block of the object. -/
theorem objectSet {index : Nat} {value : SourceValue} {targetValue : Value}
    (sourceSet : CertiLean.Runtime.ObjectSet (.heap address) index value source later)
    (assignment :
      Memory.assign composites ids.objectPointerType memory (allocation.embedding address)
        (Layout.constructorObjectFieldOffset index) .full targetValue assigned)
    (holds : good allocation source memory) : good allocation later assigned := by
  have scalarHeap := fun ready : ScalarHeapReady allocation source memory =>
    EmbeddedConstructorScalarHeapRelation.objectSet relation ready sourceSet assignment
  cases sourceSet with
  | constructor lookup payload indexFits _ =>
    have validObject := relation.sourceWellFormed.validObjects _ _ lookup
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at validObject
    obtain ⟨_, _, _, fieldsBound, _, _⟩ := validObject
    have fieldsLimit : CertiLean.RuntimeLimits.lean64.maxCtorFields = 256 := rfl
    have stored := objectFieldAssignment_store (ids := ids) (by omega) assignment
    have replaced :=
      CertiLean.Simulation.Concrete.Heap.withObjectField_of_payload payload index value
    exact keeps.replaceStore relation lookup (by rw [replaced]) ⟨_, _, _, by rw [replaced]⟩
      (by simp only [Int.ofNat_eq_natCast]; omega) stored (fun _ => scalarHeap) holds

/-- **The tie survives the store of a constructor tag**: a source `SetTag` with the assignment of
the tag to the header of the block of the object. -/
theorem setTag {tag : Nat}
    (sourceSet : CertiLean.Runtime.SetTag (.heap address) tag source later)
    (assignment :
      Memory.assign composites ProjectionHeaderClight.signedIntType memory
        (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int (UInt32.ofNat tag)) assigned)
    (holds : good allocation source memory) : good allocation later assigned := by
  have scalarHeap := fun ready : ScalarHeapReady allocation source memory =>
    EmbeddedConstructorScalarHeapRelation.setTag relation ready sourceSet assignment
  obtain ⟨_, _, stored⟩ := tagAssignment_iff.mp assignment
  cases sourceSet with
  | constructor lookup payload =>
    exact keeps.replaceStore relation lookup rfl ⟨_, _, _, payload⟩ (by decide) stored
      (fun _ => scalarHeap) holds

end Store

/-! ## The allocation of a constructor object -/

include keeps

/-- **The tie survives a `let` of a constructor**, in the form of the premise `extraTransport` of
`countedReferenceConstructorLetRecursiveScalar`, when at `scalars = true` the constructor has no
`size_t` field and fewer than eight scalar bytes (`small`). -/
theorem constructorLet {info : CtorInfo} {fvarId : FVarId}
    {primitives : CertiLean.Runtime.Primitives}
    (small : scalars = true → info.usize = 0 ∧ info.ssize < 8)
    {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
    {sourceState evaluatedState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    {value : CertiLean.Runtime.Value}
    (allocated : sourceState.allocateConstructor info values = (evaluatedState, value))
    (extension : allocation.Extends laterAllocation)
    (frames : ∀ address found, sourceState.heap address = some found →
      address < allocation.sourceNext ∧
        targetMemory.PreservesReservedBlocks
          (fun block => block = allocation.embedding address) laterMemory)
    (related : ∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
      targetMemory)
    (scalarHeap : info.usize = 0 → info.ssize < 8 →
      EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap targetMemory →
        EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
          ((CertiLean.Runtime.model primitives).write evaluatedState fvarId value).heap laterMemory)
    (holds : good allocation sourceState targetMemory) :
    good laterAllocation ((CertiLean.Runtime.model primitives).write evaluatedState fvarId value)
      laterMemory := by
  obtain ⟨_, relation⟩ := related
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
  exact keeps.allocateConstructor holds relation extension
    (fun address object found => (frames address object found).2)
    fun on => scalarHeap (small on).1 (small on).2

end KeepsRouteStep

/-! ## The allocation of a closure by a partial application -/

/-- **A tie that survives the allocation of a closure survives a partial application**: the run
`PapLetRun` of a `let x := pap f ys`, from an entry with the state relation of the generated
function at which the closures of the heap have their blocks at `code`. The bound on the fixed
arguments is that of the arity of the callee. -/
theorem KeepsClosureAllocation.papLet {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {directContext : Direct.Context} {code : Name → Value} {functionName : Name}
    {info : Direct.FunctionInfo}
    (callee : PapLetCallee program runtime directContext code functionName info)
    {state : PapLetState program runtime} {declaration : LetDecl .impure}
    {arguments : Array (Arg .impure)} {values : List CertiLean.Runtime.Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsClosureAllocation code good)
    (run :
      PapLetRun program runtime projectionIds header callee.source code state declaration arguments
        values)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites state.locals
        state.allocation state.sourceState state.memory)
    (closures :
      EmbeddedClosureHeapRelation state.allocation.embedding code state.sourceState.heap
        state.memory)
    (holds : good state.allocation state.sourceState state.memory) :
    good run.finalAllocation
      ((state.sourceState.allocateClosure functionName info.signature.params.size
          values).1.write declaration.fvarId
        (state.sourceState.allocateClosure functionName info.signature.params.size values).2)
      run.finalMemory := by
  have found := state.sourceState.allocateClosure_lookup functionName info.signature.params.size
    values
  have bound : values.length < info.signature.params.size := by
    have valid := run.stateRelation.runtime.sourceWellFormed.validObjects _ _ found
    simp only [CertiLean.Runtime.HeapObject.Valid, CertiLean.Runtime.HeapObject.initialClosure]
      at valid
    exact valid.2.2.2.2.1
  have frontier := (run.memoryRun.preservesReservedBlocks (reserved := fun _ => False) nofun
    nofun).frontierMonotone
  refine keeps relation.runtime rfl (state.allocation.extend_extends.trans run.extension)
    (Nat.le_trans frontier run.preservation.frontierMonotone) (fun address object lookup => ?_)
    ⟨_, _, _, rfl, Nat.lt_trans bound callee.arityFit,
      run.closureRelation closures _ _ _ _ _ found rfl⟩ holds
  have valid := relation.runtime.heapBlockValid lookup
  exact (run.memoryRun.agreesAt valid fun equal => relation.runtime.heapBlock_not_reserved lookup
      ⟨run.memoryRun.identifier, run.memoryRun.type, equal ▸ run.memoryRun.localLookup⟩).trans
    (run.preservation.agrees _ (Nat.lt_of_lt_of_le valid frontier))

end CertiLean.CompCert.V318.Concrete.Runtime
