/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.CompCert.V318.Semantics.Unrebase
import CertiLean.Simulation.Concrete.Call.WarmLet
import CertiLean.Simulation.Concrete.Closure.Application
import CertiLean.Simulation.Main.RuntimeExtension

/-!
# The runs of the callees of closures inside a root frame

`countedApplicationsRefineWith` turns the runs of the callees of closures (`CalleesRunWith`) into
the contract of `lean_apply_n` (`CountedApplicationsRefineWith`) at every list of premises that the
steps of `lean_apply_n` itself keep. This module gives both sides for a body in a root frame:

* `RootFrame.WarmWithin.keepsIncrementZero`, `.keepsDecrement`, `.keepsRelease`: the caller worlds
  of a root frame are kept by the count writes and the free of `lean_apply_n`, for these write only
  blocks of the source heap, which the reserved blocks of the frame avoid
  (`RootFrame.WarmWithin.avoids`);
* `CountedStoppedCallRunWith.within`, `CalleesRunWith.within`: a run of a callee at any reserved
  blocks keeps the frame, for it can be made at the blocks of the frame as well;
* `ClightCallRunAt.stoppedWith`: a call run into a caller frame, as the claims of a module give it,
  is the run of the callee of a closure, in a runtime with one trace; `argumentsCasted_of_objects`
  discharges its premise on the casts for parameters of object types;
* `CountedStoppedCallRunWith.externalUnion`, `CalleesRunWith.externalUnion`,
  `CountedApplicationsRefineWith.externalUnion`: runs and contracts hold in a runtime with more
  external calls;
* `CalleesRunWith.applicationsWithin`: together, the contract of `lean_apply_n` at a premise `good`
  and the caller worlds of a frame, in every runtime with the layer of closure applications.

All results are operational refinement statements (compiler IR → C refinement).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace RootFrame.WarmWithin

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
  {rootMemory : Memory.State} {returnType : Expr}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation}

/-- The blocks of the source heap in a caller world of the frame are not among its `reserved`
blocks: the root world avoids them, and the later worlds take new blocks. -/
theorem avoids {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (within :
      RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
        allocation state memory) :
    allocation.embedding.Avoids reserved :=
  within.2.2.1.avoids within.1.2.1 fun block isReserved =>
    Nat.lt_of_lt_of_le (within.1.1 block isReserved) within.1.2.2.1

/-- A caller world of the frame stays one in a later memory that keeps the `reserved` blocks, at
every source state. -/
theorem later {allocation : BlockAllocation} {state laterState : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (preserved : memory.PreservesReservedBlocks reserved laterMemory)
    (within :
      RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
        allocation state memory) :
    RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
      allocation laterState laterMemory :=
  ⟨within.1, within.2.1, within.2.2.1, within.2.2.2.trans preserved⟩

/-- The caller worlds of the frame are kept by a source increment and its count write
(`KeepsIncrementZero`). -/
theorem keepsIncrementZero :
    KeepsIncrementZero
      (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation) := by
  intro _ _ allocation source _ _ _ sourceValue _ _ relation _ step effect within
  refine within.later (IncrementTarget.preservesReservedBlocks within.avoids ?_ effect)
  rintro address rfl
  cases step with
  | heap lookup => exact relation.heapAddressBelow lookup

/-- The caller worlds of the frame are kept by a non-final source decrement and its count write
(`KeepsDecrement`). -/
theorem keepsDecrement :
    KeepsDecrement
      (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation) := by
  intro _ _ allocation source _ _ _ address _ _ relation step effect within
  obtain ⟨_, _, _, _, stored⟩ := effect
  cases step with
  | heap lookup _ =>
      exact within.later
        (Memory.State.PreservesReservedBlocks.store
          (within.avoids address (relation.heapAddressBelow lookup)) stored)

/-- The caller worlds of the frame are kept by the erasure of a source object and the free of its
block (`KeepsRelease`). -/
theorem keepsRelease :
    KeepsRelease
      (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation) := by
  intro _ _ allocation source memory freed address _ _ _ relation lookup freedEquation within
  refine within.later ⟨?_, fun observed member => ?_⟩
  · rw [Memory.State.nextBlock_free freedEquation]
    exact Nat.le_refl _
  · exact Memory.State.free_agreesAt_of_ne
      (fun equal : observed = allocation.embedding address =>
        within.avoids address (relation.heapAddressBelow lookup) (equal ▸ member))
      freedEquation

end RootFrame.WarmWithin

section Runs

variable {program : CheckedProgram} {base : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {code : Name → Value}
  {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}

/-- A counted run of the callee of a closure over `base` is one over every runtime with more
external calls. -/
theorem CountedStoppedCallRunWith.externalUnion {function : Clight.Function} {headroom : Nat}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      CountedStoppedCallRunWith program base projectionIds code function headroom extra arguments
        state finalState result)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop) :
    CountedStoppedCallRunWith program (Runtime.externalUnion base added) projectionIds code function
      headroom extra arguments state finalState result := by
  intro reserved allocation memory argumentValues relation counts closures held valid related
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues relation counts closures held valid related
  exact ⟨resultValue, finalMemory, finalAllocation, traces,
    Steps.ofRuntimeExtension (base := base)
      (externalCall := (Runtime.externalUnion base added).externalCall) Or.inl steps, rest⟩

/-- Calls that are runs over `base` are runs over every runtime with more external calls. -/
theorem CalleesRunWith.externalUnion
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (callees : CalleesRunWith program base projectionIds code call extra)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop) :
    CalleesRunWith program (Runtime.externalUnion base added) projectionIds code call extra := by
  intro name arguments state finalState result called
  obtain ⟨function, found, type, run⟩ := callees name arguments state finalState result called
  exact ⟨function, found, type, run.externalUnion added⟩

/-- The contract of `lean_apply_n` over a runtime holds over every runtime with more external
calls. -/
theorem CountedApplicationsRefineWith.externalUnion
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {headroom : Nat}
    (applications :
      CountedApplicationsRefineWith base projectionIds code applyClosure headroom extra)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop) :
    CountedApplicationsRefineWith (Runtime.externalUnion base added) projectionIds code applyClosure
      headroom extra := by
  intro closure arguments state finalState result applied
  obtain ⟨reads, run⟩ := applications closure arguments state finalState result applied
  refine ⟨reads, fun arity length_eq reserved allocation memory closureValue argumentValues relation
    counts closures held valid related => ?_⟩
  obtain ⟨resultValue, finalMemory, finalAllocation, called, rest⟩ :=
    run arity length_eq reserved allocation memory closureValue argumentValues relation counts
      closures held valid related
  exact ⟨resultValue, finalMemory, finalAllocation, Or.inl called, rest⟩

/-- **The run of the callee of a closure keeps a root frame.** From a caller world of a root frame
(`RootFrame.WarmWithin`) at reserved blocks `callerReserved`, the callee runs at `callerReserved`
together with the frame's blocks, which the world avoids and which are valid in its memory. So the
final memory keeps both sets of blocks, and the final world is a caller world of the frame. -/
theorem CountedStoppedCallRunWith.within {function : Clight.Function} {headroom : Nat}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      CountedStoppedCallRunWith program base projectionIds code function headroom extra arguments
        state finalState result)
    {runtime : Runtime.Interface}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} :
    CountedStoppedCallRunWith program base projectionIds code function headroom
      (extra ++
        [RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation])
      arguments state finalState result := by
  intro callerReserved allocation memory argumentValues relation counts closures held valid related
  have within := held _ (List.mem_append_right extra (List.mem_singleton_self _))
  have avoids := within.avoids
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, silent, extension, frame, final,
      finalCounts, finalClosures, finalHeld, valueRelated⟩ :=
    run (fun block => callerReserved block ∨ reserved block) allocation memory argumentValues
      { relation with
        avoidsReserved := fun address below isReserved =>
          isReserved.elim (relation.avoidsReserved address below) (avoids address below) }
      counts closures (fun premise member => held premise (List.mem_append_left _ member))
      (fun block isReserved =>
        isReserved.elim (valid block) fun frameReserved =>
          within.2.2.2.validBlock (within.1.1 block frameReserved))
      related
  refine ⟨resultValue, finalMemory, finalAllocation, traces, steps, silent, extension,
    frame.mono fun _ => Or.inl,
    { final with
      avoidsReserved := fun address below isReserved =>
        final.avoidsReserved address below (Or.inl isReserved) },
    finalCounts, finalClosures, fun premise member => ?_, valueRelated⟩
  rcases List.mem_append.mp member with member | member
  · exact finalHeld premise member
  · obtain rfl := List.mem_singleton.mp member
    exact ⟨within.1, within.2.1, within.2.2.1.trans extension,
      within.2.2.2.trans (frame.mono fun _ => Or.inr)⟩

/-- **The runs of the callees of closures keep a root frame** (`CountedStoppedCallRunWith.within` at
each call). -/
theorem CalleesRunWith.within
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (callees : CalleesRunWith program base projectionIds code call extra)
    {runtime : Runtime.Interface}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} :
    CalleesRunWith program base projectionIds code call
      (extra ++
        [RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
          rootAllocation]) := by
  intro name arguments state finalState result called
  obtain ⟨function, found, type, run⟩ := callees name arguments state finalState result called
  exact ⟨function, found, type, run.within⟩

/-- **A call run into a caller frame is the run of the callee of a closure.** Let the premise `good`
hold exactly when the counts at `headroom`, the closure blocks at `code` and every member of `extra`
do (`holds`). In a runtime with one trace (`silent`), and for arguments whose C values the casts to
the parameter types fix (`casted`), a call that runs at `good` into every caller frame returns to
`stop`, the frame that `lean_apply_n` makes. -/
theorem ClightCallRunAt.stoppedWith
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {headroom : Nat} {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (silent : ∀ trace : base.Trace, trace = base.emptyTrace)
    (casted :
      ∀ {allocation : BlockAllocation} {memory : Memory.State} {values : List Value},
        allocation.ArgumentsRelation arguments values →
          ArgumentsCasted program base memory (function.parameters.map Prod.snd) values)
    (holds :
      ∀ (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State),
        good allocation state memory ↔
          CountsReady headroom allocation state memory ∧
            EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
              ∀ premise ∈ extra, premise allocation state memory)
    (run :
      ClightCallRunAt good program base projectionIds function resultTyped arguments state
        finalState result) :
    CountedStoppedCallRunWith program base projectionIds code function headroom extra arguments
      state finalState result := by
  intro reserved allocation memory argumentValues relation counts closures held valid related
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalHolds, valueRelated, -⟩ :=
    run reserved allocation memory argumentValues function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one relation
      ((holds _ _ _).mpr ⟨counts, closures, held⟩) valid related (casted related)
  obtain ⟨finalCounts, finalClosures, finalHeld⟩ := (holds _ _ _).mp finalHolds
  obtain ⟨before, returned⟩ := ClightSemantics.Steps.returning_of_callReturn steps
  exact ⟨resultValue, finalMemory, finalAllocation, before, returned, fun trace _ => silent trace,
    extension, frame, final, finalCounts, finalClosures, finalHeld, valueRelated⟩

/-- The C values related to arguments of parameters of object types are fixed by the casts to
`lean_object *`. -/
theorem argumentsCasted_of_objects {memory : Memory.State} {allocation : BlockAllocation} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
      {values : List Value},
      (∀ parameter ∈ parameters, Direct.isObjectType parameter.type = true) →
      ParametersTyped parameters arguments →
      allocation.ArgumentsRelation arguments values →
      ArgumentsCasted program base memory
        (List.replicate parameters.length
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) values
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, objects, .cons typed typedTail, .cons related relatedTail =>
    .cons
      (Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory)
        (typed.canonicalFor
          (Direct.ofImpureType_of_isObjectType _ (objects _ (List.mem_cons_self ..)))
          (RuntimeHeaderClight.ofType_leanObjectPointer _) related.representation))
      (argumentsCasted_of_objects
        (fun parameter member => objects parameter (List.mem_cons_of_mem _ member)) typedTail
        relatedTail)

/-- **The contract of `lean_apply_n` inside a root frame.** Let the calls of `call` be runs over
`base` at a premise `good` and the caller worlds of a root frame (`callees`) that keep the locals of
the caller (`reads`), and let the increments, the decrements and the free of `lean_apply_n` keep
`good`. Then in every runtime with the layer of closure applications over `base`, the matched
applications of these calls refine `lean_apply_n` at `good` and the caller worlds of the frame.
Calls that are runs at `good` alone are runs in every frame (`CalleesRunWith.within`). -/
theorem CalleesRunWith.applicationsWithin
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {runtime : Runtime.Interface}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    (callees :
      CalleesRunWith program base projectionIds code call
        [good, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
          rootAllocation])
    (reads :
      ∀ name arguments state finalState result, call name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (increments : KeepsIncrementZero good) (decrements : KeepsDecrement good)
    (releases : KeepsRelease good)
    (added :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop) :
    CountedApplicationsRefineWith
      (Runtime.externalUnion (ClosureApplicationRuntimeLayer.extend program base) added)
      projectionIds code (MatchedApplyClosure call) 0
      [good, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
        rootAllocation] := by
  have kept : ∀ {keeps : (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) → Prop},
      keeps good →
      keeps (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
        rootAllocation) →
      ∀ premise ∈ [good, RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
        rootAllocation], keeps premise := by
    intro keeps first second premise member
    rcases List.mem_cons.mp member with rfl | member
    · exact first
    · obtain rfl := List.mem_singleton.mp member
      exact second
  exact (countedApplicationsRefineWith callees reads
    (kept (keeps := fun premise => KeepsIncrementZero premise) increments
      RootFrame.WarmWithin.keepsIncrementZero)
    (kept (keeps := fun premise => KeepsDecrement premise) decrements
      RootFrame.WarmWithin.keepsDecrement)
    (kept (keeps := fun premise => KeepsRelease premise) releases
      RootFrame.WarmWithin.keepsRelease)).externalUnion added

end Runs

end CertiLean.CompCert.V318.Concrete.Runtime
