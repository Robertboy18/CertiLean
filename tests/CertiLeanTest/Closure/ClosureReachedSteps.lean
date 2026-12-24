/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.ReachedSteps

/-!
# A constructor object, then a closure, then a call at a reached memory

From the initial memory of the program of every closing input, the emitted `lean_alloc_ctor` of a
constructor with no object field (eight scalar bytes) and then the emitted `lean_alloc_closure`
of a function that the code map points to, with no fixed argument, reach a memory
(`ClosureEntryReached.exists_construct`, `ClosureEntryReached.exists_place`), and a closure claim
at reached memories (`ClosureReachedRun`) runs its call from that memory. The example is for every
closing input, code map and called function without parameters.
-/

namespace CertiLeanTest.Closure.ClosureReachedSteps

open Lean
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- A constructor with no object field and eight scalar bytes. -/
def scalarPair : Lean.Compiler.LCNF.CtorInfo :=
  { name := `scalarPair, cidx := 0, size := 0, usize := 0, ssize := 8 }

/-- The constructor object and the closure, then the call of a closure claim at reached memories
from the memory they reach. -/
example (input : Closing.Input) (code : Name → Value) (function : Name) (block : Block)
    (offset : Offset) (codePointer : code function = .pointer block offset)
    {runtime : Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : Clight.Function} (noParameters : callee.parameters = [])
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {finalOf : CertiLean.Runtime.State → CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : ∀ state, ClosureReachedRun input.program runtime projectionIds code callee resultTyped
      [] state (finalOf state) result)
    (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel input.program runtime))
    (continuation : ClightSemantics.Continuation (clightModel input.program runtime))
    (temporary : Clight.Ident) :
    ∃ (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject)
      (memory : Memory.State),
      ClosureEntryReached input.program code allocation.extend.extend
        (((GroundStatics.initialSourceOf allocation.sourceNext objects).allocateConstructor
          scalarPair []).1.allocateClosure function 1 []).1 memory ∧
      ∃ resultValue finalMemory traces,
        ClightSemantics.Steps (clightModel input.program runtime)
          (Clight1FunctionEntry input.program runtime)
          (.calling (.internal callee) []
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) := by
  obtain ⟨_, initialized, _, allocation, objects, world⟩ := input.emptyInitialWorld
  obtain ⟨_, constructed⟩ := (ClosureEntryReached.initial (code := code) initialized world)
    |>.exists_construct (info := scalarPair) (fields := []) (targets := [])
      (by unfold CertiLean.CtorReady; decide) rfl rfl
      (fun _ _ _ none => by simp at none) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨memory, placed⟩ := constructed.exists_place (arity := 1) (fixedArgs := [])
    (targets := []) (by decide) (by decide) codePointer rfl (fun _ _ _ none => by simp at none)
    (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨resultValue, finalMemory, _, traces, steps, -⟩ :=
    run _ _ memory [] placed .nil (by rw [noParameters]; exact .nil) caller callerLocals
      callerTemps continuation temporary
  exact ⟨allocation, objects, memory, placed, resultValue, finalMemory, traces, steps⟩

end CertiLeanTest.Closure.ClosureReachedSteps
