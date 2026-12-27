/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.WarmShaped

/-!
# The contract claim of a shaped body with self tail calls that reads statics and once cells

`GeneratedCallee.warmShapedCallRefinesAt` (`Contract/WarmShaped.lean`) states the claim of
a body that reads ground statics and once cells but makes no self tail call. A self tail call
restarts the body at `_start` at the root frame and the root allocation of its caller, where the
statics are placed and the cells are filled as at the first entry. This module states the knot of
the restarts at one root frame and the root allocations of a predicate, and the claim of a body
with self tail calls that reads both tables:

* `SelfTailCallee.startRunsAtOn_of_closedCall`: `startRunsAt_of_closedCall` at one root frame and
  the root allocations of `rooted` (`StartRunsAtOn`, `Simulation/Concrete/SelfTail/Counted.lean`);
* `SelfTailCallee.warmShapedOnCallRefinesAt`: the claim `ClightCallRunAtWarm (WithCounts 0 good)`
  of a body certified by `CountedShapedReadyAt … statics.pointers cells … true`, from the caller
  worlds whose statics are placed and whose cells are warm. The knot runs at the root frame of the
  caller world and the root allocations that extend the caller world, where the statics and the
  cells carry by `StaticValues.PlacedAt.transport` and `OnceStatics.Warm.transport`.

It holds for every program, every table of statics, every table of once cells and every stored
value of the types of the cells.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace SelfTailCallee

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/--
**The runs of the closed calls of the module of `f` from `_start` at one root frame, at the root
allocations of a predicate.** `startRunsAt_of_closedCall` at the one root frame of `reserved` and
`rootMemory` and at the root allocations of `rooted` (`StartRunsAtOn`): for the module
`[f.callee.declaration]` over `primitives` with the partial applications at its arity, whose bodies
pass the shape check (`module`) and whose primitives preserve the shapes (`primitiveShaped`,
`literal`, `boxing`) and do not call the declaration's name (`primitiveCalls`), for every entry
premise `premise` that survives a step that keeps the heap (`jumps`, `KeepsJumpUp`) and every
family `relation` of result relations that relates a returned result only to a `returning` state
of the continuation in a final world with `premise` (`opens`), every closed call is in
`f.callee.StartRunsAtOn … rooted premise` at that frame, when, for every call relation `R` of closed
calls whose calls are in `StartRunsAtOn` at that frame, the body of `f` under the shaped calls of
`R` is a located recursive simulation at that frame (at the root frame type `frameType`) on the
states of the heap-shape invariant, from every root allocation of `rooted` and every located entry
with `premise`, with the result relation `relation R` framed at the declaration's type (`body`). A
self tail call restarts the body at the frame and root allocation of its caller
(`restartAtOn_of_callsPre`), so the body is needed only there. By `Source.closedCall_induction`: the
run of a closed call is restricted to shaped calls (`HeapInvariant.exec_shapedCalls`), and
`startRunsAtOn_of_locatedOn` gives its runs from the body at the calls of the induction.
-/
theorem startRunsAtOn_of_closedCall (f : SelfTailCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (jumps : KeepsJumpUp premise) {frameType : Expr}
    {reserved : Block → Prop} {rootMemory : Memory.State} {rooted : BlockAllocation → Prop}
    {relation :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        ClightSemantics.Continuation (clightModel program runtime) →
        ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult
          (CertiLean.Runtime.model
            { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
              call := shapedCalls [f.callee.declaration] signature R }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (opens :
      ∀ {R : Source.CallRel
            (CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))}
        {continuation : ClightSemantics.Continuation (clightModel program runtime)}
        {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
        {rootAllocation : BlockAllocation} {result : CertiLean.Runtime.Value}
        {bodyState : CertiLean.Runtime.State}
        {targetState : ClightSemantics.State (clightModel program runtime)},
        relation R continuation targetLocals rootAllocation (.returned result bodyState)
            targetState →
          ∃ targetValue finalMemory,
            targetState = .returning targetValue continuation finalMemory ∧
              ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
                AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation
                  bodyState finalMemory ∧
                premise finalAllocation bodyState finalMemory ∧
                finalAllocation.ValueRelation result targetValue)
    (body :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          f.callee.StartRunsAtOn [f.callee.declaration] signature
            (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) rooted premise
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
            projectionIds name arguments state finalState result) →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          rooted rootAllocation →
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              f.callee.lowered.function targetLocals →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, frameType⟩)
              (some (HeapInvariant (signature.locals f.callee.declaration.name))) program
              runtime
              { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                call := shapedCalls [f.callee.declaration] signature R }
              projectionIds f.callee.directContext f.callee.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation reserved rootMemory f.callee.declaration.type
                (relation R continuation.callContinuation targetLocals rootAllocation))
              f.callee.code [] none [premise]) :
    ∀ name arguments state finalState result,
      Source.closedCall
          (rt := CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
          [f.callee.declaration]
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result →
        f.callee.StartRunsAtOn [f.callee.declaration] signature
          (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) rooted premise
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
          projectionIds name arguments state finalState result := by
  intro name arguments state finalState result closed
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      f.callee.StartRunsAtOn [f.callee.declaration] signature
        (some ⟨reserved, rootMemory, f.callee.declaration.type⟩) rooted premise
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
        projectionIds name arguments state finalState result)
    (fun _ _ _ _ _ primitive _ _ same => by
      subst same
      exact (primitiveCalls _ _ _ _ primitive).elim) ?_ closed
  intro R closedR runs d member code value arguments state entryState result bodyState bound
    execution
  obtain rfl := List.mem_singleton.1 member
  have code_eq : code = f.callee.code := by
    have sameValue := value.symm.trans f.callee.value
    injection sameValue
  subst code_eq
  intro shaped below named
  exact f.callee.startRunsAtOn_of_locatedOn jumps
    (calls := shapedCalls [f.callee.declaration] signature R)
    (invariant := some (HeapInvariant (signature.locals f.callee.declaration.name)))
    (relation := relation R) opens
    (fun rootedAt allocated admissible =>
      .ofJoinFree f.callee.joinPoints admissible
        (body R closedR runs _ _ _ _ _ rootedAt allocated)) bound
    (fun shaped below =>
      HeapInvariant.bindParams_enter (shaped _ (List.mem_singleton.mpr rfl) rfl) below bound)
    (HeapInvariant.exec_shapedCalls
      (primitives :=
        { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
          call := R })
      (result := signature.result f.callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
      (CallsShaped.mono closedR (closedCall_callsShaped literal boxing primitiveShaped module))
      execution (module _ (List.mem_singleton.mpr rfl) _ f.callee.value)
      (HeapInvariant.bindParams_enter (shaped _ (List.mem_singleton.mpr rfl) rfl) below bound))
    shaped below named

end SelfTailCallee

section WarmShapedTails

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}

/--
**The contract claim of a counted shaped body with self tail calls that reads ground statics and
once cells.** `GeneratedCallee.warmShapedCallRefinesAt` for a body certified by
`CountedShapedReadyAt … statics.pointers cells claims … true` (its `body` arms may make self tail
calls and read the ground statics of `statics` and the once cells of `cells`), when the primitives
do not call the declaration's name (`primitiveCalls`) and `good` survives the assignments of a self
tail call (`jumps`, `KeepsJump`): every terminating run of the body from shaped arguments in the
model of the closed calls of `[f.callee.declaration]` over `primitives` gives a
`ClightCallRunAtWarm (WithCounts 0 good)` of the generated function from the non-void entries of
the arguments (`nonvoidEntries`, as the calls of a module take them), from every caller world whose
statics are placed (`StaticValues.PlacedAt`) and whose cells are warm (`OnceStatics.Warm`).

A self tail call restarts the body at the root frame and the root allocation of its caller, so the
statics are placed and the cells are filled at every restart as at the first entry. The closed
calls of the module are in `f.callee.StartRunsAtOn` at the root frame of the caller world and the
root allocations that extend the caller world (`startRunsAtOn_of_closedCall`), whose body is
`CountedShapedReadyAt.countedRecursiveAt` with the statics transported along the extension
(`StaticValues.PlacedAt.transport`), the cells filled by `RootFrame.OnceFilled.of_warm` and the self
tail calls restarted by `restartAtOn_of_callsPre`; the first entry is that body at the closed calls,
and the call is `ClightCallRunAt.of_locatedRecursiveOn_warm`. It holds for every program, every pair
of tables and every stored value.
-/
theorem SelfTailCallee.warmShapedOnCallRefinesAt (f : SelfTailCallee program runtime)
    {claims : ObjectShape → Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good) (jumps : KeepsJump good)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineAt (WithCounts 0 good) program runtime projectionIds [f.callee.declaration]
            functions R)
    (unmapped : functions f.callee.declaration.name = none)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {statics : StaticValues} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue}
    (staticReads :
      ∀ entry ∈ statics.pointers, entry.1 ≠ f.callee.declaration.name ∧
        ∀ {arguments state finalState result}, primitives.call entry.1 arguments state finalState
          result → finalState = state ∧ result = statics.value entry.1)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (onceReads :
      ∀ entry ∈ cells, entry.1 ≠ f.callee.declaration.name ∧
        ∀ {arguments state finalState result}, primitives.call entry.1 arguments state finalState
          result → finalState = state ∧ result = value entry.1)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee statics.pointers cells claims (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code) :
    ∀ (arguments : List CertiLean.Runtime.Value)
      (state entryState bodyState : CertiLean.Runtime.State)
      (result : CertiLean.Runtime.Value),
      ParametersTyped f.callee.declaration.params.toList arguments →
      ParametersShaped (signature.locals f.callee.declaration.name) state.heap
        f.callee.declaration.params.toList arguments →
      state.HeapBelowNext →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration]))
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration]))
          JoinEnv.empty entryState f.callee.code (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good)
        (fun reserved allocation memory =>
          statics.PlacedAt f.callee.directContext program.input reserved allocation memory ∧
            (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
              program.input reserved allocation memory)
        program runtime projectionIds f.callee.lowered.function
        (GeneratedValueType · f.callee.declaration.type)
        (nonvoidEntries f.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  intro arguments state entryState bodyState result typedArguments shaped below bound execution
  have restricted :=
    HeapInvariant.exec_shapedCalls
      (primitives := primitives.closeCalls [f.callee.declaration])
      (result := signature.result f.callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
      (closedCall_callsShaped literal boxing primitiveShaped module) execution
      (module _ (List.mem_singleton.mpr rfl) _ f.callee.value)
      (HeapInvariant.bindParams_enter shaped below bound)
  have boundHeap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  refine ClightCallRunAt.of_locatedRecursiveOn_warm f.callee
    (primitives :=
      { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
        call := shapedCalls [f.callee.declaration] signature
          (primitives.closeCalls [f.callee.declaration]).call })
    (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
    (warm := fun reserved allocation memory =>
      (statics.PlacedAt f.callee.directContext program.input reserved allocation memory ∧
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
          program.input reserved allocation memory) ∧
        ∀ block, reserved block → memory.validBlock block)
    (invariant := some (HeapInvariant (signature.locals f.callee.declaration.name))) ?_
    ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (shapedCalls [f.callee.declaration] signature
          (primitives.closeCalls [f.callee.declaration]).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (primitives.closeCalls [f.callee.declaration]).call _ _ _).symm.trans bound))
    (SourceStateTyped.of_bindParams f.callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (fun _ _ _ _ _ => HeapInvariant.bindParams_enter shaped below bound)
    (fun _ _ _ _ _ entryRelation both extension preserved =>
      ⟨both.1.of_bindParams entryRelation bound extension preserved,
        keeps.heap (keeps.preserve both.2 entryRelation extension preserved) boundHeap⟩)
    restricted (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩) reserved allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary relation holds
    reservedValid ⟨warmed, reservedValid⟩ related casted
  rintro callerReserved callerAllocation callerMemory - ⟨⟨placed, cellsWarm⟩, valid⟩ entryLocals
    allocated rootAllocation extension
  have step :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        (∀ name arguments state finalState result, R name arguments state finalState result →
          f.callee.StartRunsAtOn [f.callee.declaration] signature
            (some ⟨callerReserved, callerMemory, f.callee.declaration.type⟩)
            callerAllocation.Extends (WithCounts 0 good)
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
            projectionIds name arguments state finalState result) →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (rootAllocation : BlockAllocation) (result : CertiLean.Runtime.Value)
          (bodyState : CertiLean.Runtime.State),
          callerAllocation.Extends rootAllocation →
          ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
              f.callee.lowered.function targetLocals →
            LocatedRecursiveWith (some ⟨callerReserved, callerMemory, f.callee.declaration.type⟩)
              (some (HeapInvariant (signature.locals f.callee.declaration.name))) program
              runtime
              { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                call := shapedCalls [f.callee.declaration] signature R }
              projectionIds f.callee.directContext f.callee.lowered continuation continuation
              targetLocals rootAllocation JoinEnv.empty (.returned result bodyState)
              (FramedResultRelation callerReserved callerMemory f.callee.declaration.type
                (ResultRelationAt (WithCounts 0 good) program runtime
                  { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
                    call := shapedCalls [f.callee.declaration] signature R }
                  projectionIds continuation.callContinuation targetLocals rootAllocation))
              f.callee.code [] none [WithCounts 0 good] :=
    fun R closedR runs _ _ _ _ _ rootedAt allocated =>
      ready.countedRecursiveAt checkedProgramInput baseContext_eq
        (fun _ _ _ _ _ call => Source.Model.closedCall_withArrayCalls (closedR _ _ _ _ _ call.1))
        keeps keepsIncrement keepsStore keepsPreserve keepsLet
        (refined _ fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
        (CallsRefineWith.entries_of_unmapped
          (run := ClightCallRunAt (WithCounts 0 good) program runtime projectionIds)
          (fun _ member => by rw [List.mem_singleton.1 member]; exact unmapped)
          (refined _ fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1))
        (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id)
          fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
        tagRuns f.callee.returnTypesReady allocated
        (placed.transport rootedAt (Memory.State.PreservesReservedBlocks.refl _ _))
        (fun entry member _ _ _ _ call =>
          (staticReads entry member).2
            (shapedCalls_closeCalls_of_ne (staticReads entry member).1
              ⟨closedR _ _ _ _ _ call.1, call.2⟩))
        valueTyped
        (fun member _ _ initSymbol =>
          RootFrame.OnceFilled.of_warm
            (cellsWarm.transport rootedAt (Memory.State.PreservesReservedBlocks.refl _ _))
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid
            initSymbol)
        (fun entry member _ _ _ _ call =>
          (onceReads entry member).2
            (shapedCalls_closeCalls_of_ne (onceReads entry member).1
              ⟨closedR _ _ _ _ _ call.1, call.2⟩))
        (fun _ _ argumentArray resultId =>
          f.callee.restartAtOn_of_callsPre (KeepsJump.up (KeepsJump.withCounts jumps 0))
            (fun _ _ _ held => held _ List.mem_cons_self)
            (calls := shapedCalls [f.callee.declaration] signature R)
            (pre := fun _ _ _ => True) (fun _ _ _ _ _ call _ => runs _ _ _ _ _ call.1)
            (fun _ _ _ _ _ call _ => call.2.1) rootedAt
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            argumentArray resultId fun _ _ _ _ _ _ => trivial)
  have knot :=
    f.startRunsAtOn_of_closedCall literal boxing primitiveShaped primitiveCalls module
      (KeepsJump.up (KeepsJump.withCounts jumps 0)) (frameType := f.callee.declaration.type)
      (reserved := callerReserved) (rootMemory := callerMemory)
      (rooted := callerAllocation.Extends)
      (relation := fun R continuation targetLocals rootAllocation =>
        ResultRelationAt (WithCounts 0 good) program runtime
          { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
            call := shapedCalls [f.callee.declaration] signature R }
          projectionIds continuation targetLocals rootAllocation)
      (fun related => ResultRelationAt.returned_iff.mp related) step
  exact step _ (fun _ _ _ _ _ call => call) (fun _ _ _ _ _ call => knot _ _ _ _ _ call) _ _ _ _ _
    extension allocated

end WarmShapedTails

end CertiLean.CompCert.V318.Concrete.Runtime
