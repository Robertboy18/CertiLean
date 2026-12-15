/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.BodyReady

/-!
# The closure heap relation across a tag update, an object store and a box

`EmbeddedClosureHeapRelation.replaceObject` (`Simulation/Concrete/Closure/BodyReady.lean`) carries
the closure heap relation across the replacement of a constructor object at a memory that keeps
every block but the object's own. The examples below apply it to every source `SetTag` and
`ObjectSet` of a heap object, at the premise that the external calls of these steps provide
(`GeneratedFunctionStateRelation.exists_setTagCall`, `.exists_objectSetCall`), and carry the
relation across every box, which adds no closure object. The last example gives the law of every
partial application at a code map `code` that sends every function to the block of its emitted C
function: it runs the step at `code`, where the run keeps the closure heap relation
(`PapLetRun.closureRelation`). They are the cores of the laws `keepsSetTag`, `keepsObjectSet`,
`keepsBox` and `keepsPap` of `CalleeBodyReadyWith.countedReturnRecursiveAt` at the closure heap
relation, for every program, frame, world, state, memory and code map.
-/

namespace CertiLeanTest.Closure.ReplaceKeeps

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime

example {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {code : Name → Value} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {address : SourceAddress} {tag : Nat}
    (holds : EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation source memory)
    (step : CertiLean.Runtime.SetTag (.heap address) tag source later)
    (others :
      memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
        laterMemory) :
    EmbeddedClosureHeapRelation allocation.embedding code later.heap laterMemory := by
  cases step with
  | constructor lookup payload =>
      exact EmbeddedClosureHeapRelation.replaceObject relation.runtime lookup ⟨_, _, _, payload⟩
        others holds

example {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {code : Name → Value} {source later : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {address : SourceAddress} {index : Nat}
    {value : SourceValue}
    (holds : EmbeddedClosureHeapRelation allocation.embedding code source.heap memory)
    (relation :
      GeneratedFunctionStateRelation ids program.composites locals allocation source memory)
    (step : CertiLean.Runtime.ObjectSet (.heap address) index value source later)
    (others :
      memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
        laterMemory) :
    EmbeddedClosureHeapRelation allocation.embedding code later.heap laterMemory := by
  cases step with
  | constructor lookup payload =>
      refine EmbeddedClosureHeapRelation.replaceObject relation.runtime lookup ?_ others holds
      simp [CertiLean.Runtime.HeapObject.withObjectField, payload]

example {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {code : Name → Value}
    {state evaluatedState : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    {type} {input boxed : CertiLean.Runtime.Value}
    (holds : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preservation : memory.PreservesExistingBlocks laterMemory)
    (box : CertiLean.Runtime.BoxEvaluation .little type input state evaluatedState boxed) :
    EmbeddedClosureHeapRelation laterAllocation.embedding code evaluatedState.heap laterMemory :=
  fun address object function arity fixedArgs lookup payload =>
    (holds.transport (fun _ _ found => relation.heapAddressBelow found) extension preservation)
      address object function arity fixedArgs (box.closure_lookup lookup payload) payload

open Lean.Compiler.LCNF CertiLean.EmitC.Simulation CertiLean.EmitC.RuntimeRefinement in
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context} {code : Name → Value}
    (pointsTo :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source : PartialApplicationSourceFunction directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    {functionName : Name} {info : Direct.FunctionInfo} {papCode : Name → Value}
    (papCallee : PapLetCallee program runtime directContext papCode functionName info) :
    ∃ chosen : Name → Value,
      (∀ block,
        (clightModel program runtime).findSymbol papCallee.source.identifier = some block →
          chosen functionName = .pointer block Offset.zero) ∧
      ∀ ⦃header :
          PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader⦄
        ⦃state : PapLetState program runtime⦄ ⦃declaration : LetDecl .impure⦄
        ⦃arguments : Array (Arg .impure)⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        ∀ run : PapLetRun program runtime projectionIds header papCallee.source chosen state
            declaration arguments values,
          EmbeddedClosureHeapRelation state.allocation.embedding code state.sourceState.heap
              state.memory →
            EmbeddedClosureHeapRelation run.finalAllocation.embedding code
              ((state.sourceState.allocateClosure functionName info.signature.params.size
                  values).1.write declaration.fvarId
                (state.sourceState.allocateClosure functionName info.signature.params.size
                  values).2).heap
              run.finalMemory :=
  ⟨code, pointsTo papCallee.source, fun _ _ _ _ _ run holds => by
    rw [CertiLean.Runtime.State.write_heap]
    exact run.closureRelation holds⟩

end CertiLeanTest.Closure.ReplaceKeeps
