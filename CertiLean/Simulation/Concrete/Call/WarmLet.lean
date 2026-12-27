/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Let
public import CertiLean.Simulation.Concrete.Call.Warm

/-!
# Warm calls inside a framed body

A body simulated in a root frame `⟨reserved, rootMemory, returnType⟩` (`FramedLocatedRecursive`)
sees, at every located entry, a world that extends the root world and a memory that preserves the
`reserved` blocks of the root memory. When a premise `warm` of caller worlds holds at the root, it
passes to every such entry (`WarmTransport`) and to every larger set of reserved blocks
(`WarmMono`), so the calls of the body may use callees that run only from warm worlds
(`CallsRefineWarm warm`):

* `WarmMono warm`, with `StaticValues.PlacedAt.warmMono`, `OnceStatics.Warm.warmMono` and
  `WarmMono.and` as instances, and `WarmRoot warm reserved rootAllocation rootMemory`, the
  transport and the monotonicity of `warm` with `warm` at the root (`WarmRoot.true` at the trivial
  premise);
* `RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation`: the
  caller worlds of the frame, with the root premises of the frame (`RootFrame.Premises`), `warm`
  at the root, a world extending the root world and a memory preserving the frame;
  `RootFrame.WarmWithin.existing` and `.assign` keep it through the setup of a call and the store
  of its result;
* `ClightCallRunAtWarm good warm`: `ClightCallRunAt good` from the caller worlds that satisfy
  `warm`;
* `ClightCallRunAtWarm.within`: under `WarmTransport` and `WarmMono`, a call that runs from the
  warm caller worlds of `good` runs as `ClightCallRunAt` at `good` and `RootFrame.WarmWithin`: it
  runs at the caller's reserved blocks together with the frame's, from a world in which `warm`
  holds there; `ClightCallRunWarm.within` is it at the trivial `good`, and
  `CallsRefineWarm.within` gives it for every call of `CallsRefineWarm warm`;
* `LocatedRecursiveWith.drop_warmWithin`: the entry premise `RootFrame.WarmWithin` holds at every
  located entry of the frame when `warm` holds at the root, so it can be dropped.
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
open CertiLean.EmitC.Simulation

/-- The premise `warm` of caller worlds passes from a set of reserved blocks to every larger
set. -/
def WarmMono (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) : Prop :=
  ∀ ⦃reserved larger : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
    (∀ block, reserved block → larger block) → warm reserved allocation memory →
      warm larger allocation memory

/-- `WarmMono` of two premises gives it for their conjunction. -/
theorem WarmMono.and {first second : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (firstMono : WarmMono first) (secondMono : WarmMono second) :
    WarmMono fun reserved allocation memory =>
      first reserved allocation memory ∧ second reserved allocation memory :=
  fun _ _ _ _ larger holds => ⟨firstMono larger holds.1, secondMono larger holds.2⟩

/-- A table of statics placed at some reserved blocks is placed at every larger set. -/
theorem StaticValues.PlacedAt.warmMono (context : EmitC.Direct.Context)
    (input : Clight.ProgramInput) (statics : StaticValues) :
    WarmMono (statics.PlacedAt context input) :=
  fun _ _ _ _ larger placed entry member =>
    let ⟨block, word, symbol, isReserved, typed, load, related⟩ := placed entry member
    ⟨block, word, symbol, larger block isReserved, typed, load, related⟩

/-- Once cells warm at some reserved blocks are warm at every larger set. -/
theorem OnceStatics.Warm.warmMono (input : Clight.ProgramInput) (statics : OnceStatics) :
    WarmMono (statics.Warm input) :=
  fun _ _ _ _ larger warm entry member =>
    let ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, cellReserved, state, load,
      related⟩ := warm entry member
    ⟨slot, cell, target, slotSymbol, larger slot slotReserved, cellSymbol,
      larger cell cellReserved, state, load, related⟩

/-- The premise `warm` passes to later worlds (`WarmTransport`) and to larger sets of reserved
blocks (`WarmMono`), and holds at the root world `rootAllocation` and memory `rootMemory` at the
`reserved` blocks. -/
structure WarmRoot (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (reserved : Block → Prop) (rootAllocation : BlockAllocation) (rootMemory : Memory.State) :
    Prop where
  /-- `warm` passes to later worlds. -/
  transport : WarmTransport warm
  /-- `warm` passes to larger sets of reserved blocks. -/
  mono : WarmMono warm
  /-- `warm` holds at the root. -/
  root : warm reserved rootAllocation rootMemory

/-- The trivial premise holds at every root. -/
theorem WarmRoot.true (reserved : Block → Prop) (rootAllocation : BlockAllocation)
    (rootMemory : Memory.State) :
    WarmRoot (fun _ _ _ => True) reserved rootAllocation rootMemory :=
  ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, trivial⟩

/-- The caller worlds of the root frame `⟨reserved, rootMemory, returnType⟩` of the locals
`targetLocals` and the root world `rootAllocation` at a premise `warm`: the root premises of the
frame hold (`RootFrame.Premises`), `warm` holds at the root, the world extends `rootAllocation`
and the memory preserves the `reserved` blocks of `rootMemory`. -/
def RootFrame.WarmWithin {program : CheckedProgram} {runtime : Runtime.Interface}
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (reserved : Block → Prop)
    (rootMemory : Memory.State) (returnType : Expr)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  fun allocation _ memory =>
    RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals rootAllocation ∧
      warm reserved rootAllocation rootMemory ∧ rootAllocation.Extends allocation ∧
      rootMemory.PreservesReservedBlocks reserved memory

namespace RootFrame.WarmWithin

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
  {rootMemory : Memory.State} {returnType : Expr}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation}

/-- A caller world of the frame stays one in every extending world and every memory that keeps the
existing blocks (the setup of a call), at every source state. -/
theorem existing {allocation laterAllocation : BlockAllocation}
    {state laterState : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    (extension : allocation.Extends laterAllocation)
    (existing : memory.PreservesExistingBlocks laterMemory)
    (within :
      RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
        allocation state memory) :
    RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
      laterAllocation laterState laterMemory :=
  ⟨within.1, within.2.1, within.2.2.1.trans extension,
    within.2.2.2.trans
      (existing.preservesReservedBlocks fun block isReserved =>
        within.2.2.2.validBlock (within.1.1 block isReserved))⟩

/-- A caller world of the frame stays one after an assignment to a block of a local of
`targetLocals` (the store of a call's result), at every source state. -/
theorem assign {allocation : BlockAllocation} {state laterState : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {composites : CompositeEnvironment}
    {identifier : Clight.Ident} {block : Block} {localType type : Clight.CType}
    {offset : Offset} {bitfield : Bitfield} {value : Value}
    (lookup : targetLocals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation composites type memory block offset bitfield value =
        some laterMemory)
    (within :
      RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
        allocation state memory) :
    RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
      allocation laterState laterMemory :=
  ⟨within.1, within.2.1, within.2.2.1,
    within.2.2.2.assignLocation (within.1.2.2.2 lookup) assignment⟩

end RootFrame.WarmWithin

/--
`ClightCallRunAt good` from the caller worlds that satisfy `warm` at their reserved blocks: the
call of `function` runs from every caller world related to `state` that satisfies `good` and whose
reserved blocks are valid and satisfy `warm`, and the final world, source state and memory satisfy
`good` again. `ClightCallRunWarm warm` states the run without `good`; the contract route with
once reads states it at the premise that the once cells are warm (`OnceStatics.Warm`).
-/
def ClightCallRunAtWarm
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    good allocation state memory →
    (∀ block, reserved block → memory.validBlock block) →
    warm reserved allocation memory →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      good finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      resultTyped result

/--
**A warm call under a predicate runs inside a warm root frame.** When `warm` passes to later
worlds and to larger sets of reserved blocks, a call that runs from the caller worlds of `good`
that satisfy `warm` (`ClightCallRunAtWarm good warm`) runs as `ClightCallRunAt` at the caller
worlds of `good` that are caller worlds of a root frame where `warm` holds at the root
(`RootFrame.WarmWithin`). A call from such a world at reserved blocks `callerReserved` runs at
`callerReserved` together with the frame's `reserved` blocks: the world avoids the frame's blocks
(`BlockAllocation.Extends.avoids`, from the root premises), which are valid in its memory, and
`warm` holds there by transport from the root and monotonicity. The final world extends the
caller's, its memory preserves both sets of blocks, `good` holds there, and it is again a caller
world of the frame.
-/
theorem ClightCallRunAtWarm.within
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (run : ClightCallRunAtWarm good warm program runtime projectionIds function resultTyped
      arguments state finalState result)
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} :
    ClightCallRunAt (fun allocation callState memory =>
        good allocation callState memory ∧
          RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation
            allocation callState memory)
      program runtime projectionIds function resultTyped arguments state finalState result := by
  intro callerReserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary relation holdsWithin valid related casted
  obtain ⟨holds, premises, root, extension, preserved⟩ := holdsWithin
  have avoids : allocation.embedding.Avoids reserved :=
    extension.avoids premises.2.1 fun block isReserved =>
      Nat.lt_of_lt_of_le (premises.1 block isReserved) premises.2.2.1
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, finalExtension, finalFrame,
      finalRelation, finalHolds, valueRelated, resultTyped⟩ :=
    run (fun block => callerReserved block ∨ reserved block) allocation memory argumentValues
      caller callerLocals callerTemps continuation temporary
      { relation with
        avoidsReserved := fun address below isReserved =>
          isReserved.elim (relation.avoidsReserved address below) (avoids address below) }
      holds
      (fun block isReserved =>
        isReserved.elim (valid block) fun frameReserved =>
          preserved.validBlock (premises.1 block frameReserved))
      (mono (fun _ => Or.inr)
        (transport reserved rootAllocation allocation rootMemory memory root extension preserved))
      related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, finalExtension,
    finalFrame.mono fun _ => Or.inl,
    { finalRelation with
      avoidsReserved := fun address below isReserved =>
        finalRelation.avoidsReserved address below (Or.inl isReserved) },
    ⟨finalHolds, premises, root, extension.trans finalExtension,
      preserved.trans (finalFrame.mono fun _ => Or.inr)⟩,
    valueRelated, resultTyped⟩

/--
**A warm call runs inside a warm root frame.** When `warm` passes to later worlds and to larger
sets of reserved blocks, a call that runs from the caller worlds that satisfy `warm`
(`ClightCallRunWarm warm`) runs as `ClightCallRunAt` at the caller worlds of a root frame where
`warm` holds at the root (`RootFrame.WarmWithin`): `ClightCallRunAtWarm.within` at the trivial
predicate `good`.
-/
theorem ClightCallRunWarm.within {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (run : ClightCallRunWarm warm program runtime projectionIds function resultTyped arguments state
      finalState result)
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} :
    ClightCallRunAt (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
      rootAllocation) program runtime projectionIds function resultTyped arguments state finalState
      result :=
  fun callerReserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation within valid related casted =>
    let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        finalWithin, valueRelated, resultTyped⟩ :=
      ClightCallRunAtWarm.within (good := fun _ _ _ => True) (reserved := reserved)
        (rootMemory := rootMemory) (returnType := returnType) (targetLocals := targetLocals)
        (rootAllocation := rootAllocation) transport mono
        (fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
            temporary relation _ valid warmed related casted =>
          let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
              valueRelated, resultTyped⟩ :=
            run reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary relation warmed valid related casted
          ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
            trivial, valueRelated, resultTyped⟩)
        callerReserved allocation memory argumentValues caller callerLocals callerTemps
        continuation temporary relation ⟨trivial, within⟩ valid related casted
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalWithin.2, valueRelated, resultTyped⟩

/-- **Warm calls refine inside a warm root frame.** When `warm` passes to later worlds and to
larger sets of reserved blocks, calls that refine from the caller worlds that satisfy `warm`
(`CallsRefineWarm warm`) refine as `CallsRefineAt` at the caller worlds of a root frame where
`warm` holds at the root (`RootFrame.WarmWithin`): `ClightCallRunWarm.within` at each call. -/
theorem CallsRefineWarm.within {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (refined : CallsRefineWarm warm program runtime projectionIds P functions calls)
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} :
    CallsRefineAt (RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals
      rootAllocation) program runtime projectionIds P functions calls :=
  CallsRefineWith.imp
    (run' := fun _ => ClightCallRunAt (RootFrame.WarmWithin warm reserved rootMemory returnType
      targetLocals rootAllocation) program runtime projectionIds)
    refined fun _ _ _ _ _ _ _ run => ClightCallRunWarm.within transport mono run

namespace LocatedRecursiveWith

/-- The entry premise `RootFrame.WarmWithin` of the root frame `⟨reserved, rootMemory,
returnType⟩` holds at every located entry when `warm` holds at the root: the entry has the root
premises, a world extending the root world and a memory preserving the frame. So a
`LocatedRecursiveWith` at that one entry premise is one with no entry premise. -/
theorem drop_warmWithin
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {reserved : Block → Prop}
    {rootMemory : Memory.State} {returnType : Expr}
    (rootWarm : warm reserved rootAllocation rootMemory)
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        [RootFrame.WarmWithin warm reserved rootMemory returnType targetLocals rootAllocation]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root :=
  LocatedRecursiveWith.intro fun premises located typed holds extension preserved execution =>
    recursive.elim_entryPremise premises located ⟨premises, rootWarm, extension, preserved⟩ typed
      holds extension preserved execution

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
