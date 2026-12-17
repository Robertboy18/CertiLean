/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.OnceColdRun
import CertiLean.Simulation.Concrete.Call.Warm

/-!
# The once read of a cold or warm cell: `x = once(&c, &c_once, _init_c);`

`LocatedRecursiveWith.onceReadLet` (`Simulation.Concrete.Body.OnceReadLet`) runs the once read on
its warm path, for a cell filled at the root of the frame. This module runs the scalar once reads
(`lean_uint8_once` to `lean_usize_once`, `lean_float32_once`, `lean_float_once`) and the object
once read (`lean_obj_once`) from a cell that is cold or warm at the root (`OnceStatics.ColdOrWarm`),
in the concrete model whose runtime is `base` extended by the cold contract
(`OnceColdRuntimeLayer.extend`): a cold cell takes the cold path, which runs `_init_c`, writes the
slot and the cell and leaves the cell warm (`OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn`,
`OnceColdRuntimeLayer.clight1OnceCold_callReturn`, which also marks the object persistent), and a
warm cell the warm path.

* `typedOnceReadStatement_of_call`: the lowered statement `{ ; t = once(&c, &c_once, _init_c); }
  x = t;` runs to `skip` from one run of the call of the once read back to the caller.
* `LocatedRecursiveWith.onceColdReadLet`: the step lemma of the scalar once read at
  `LocatedRecursiveWith` from the root frame `⟨reserved, rootMemory, returnType⟩` at which the
  table is cold or warm, with the continuation at the root frame `⟨kept, rootMemory, returnType⟩`
  of a set `kept` of reserved blocks that are neither the slot nor the cell of the read: a cold
  read writes these two blocks, so the continuation keeps only `kept`.
* `Memory.State.PreservesReservedBlocks.keptCells`: the frame of a cold read, which keeps every
  reserved block but the slot and the cell, keeps the locals and every block of `kept`.
* `LocatedRecursiveWith.onceReadLet_of_call`: the step of the once read at every IR type, objects
  included, from the source call of the closed term and the cold call of the read at every world
  reached at the read, which keeps the caller's locals and `kept`; the source call may change the
  state and its result (the first read of an object cell runs the initializer, which allocates),
  and returns the stored value of a filled cell without a change.
* `LocatedRecursiveWith.onceColdReadLet_of_cold`: its instance whose source calls leave the state
  unchanged and return one value; the step above is in turn its instance with the cold call
  `clight1ScalarOnceCold_callReturn`.
* `LocatedRecursiveWith.onceObjectReadLet`: the object once read `lean_obj_once`, its instance at
  the object pointer type whose source call on an empty cell is the first read
  `ClosedConstantRead` (the run of the initializer, then `lean_mark_persistent`), as in
  `Runtime.Primitives.withOnceCells`, with the cold call `clight1OnceCold_callReturn`.
* `LocatedRecursiveWith.onceObjectReadLetWarm`: the same read when the initializer refines only
  from the caller worlds that satisfy a premise `warm` (`ClightCallRunWarm`), with the cold call
  `clight1OnceCold_callReturn_of_run`: `warm` holds at the world of the run of `_init_c` when it
  holds at every later world of the root frame that keeps the reserved blocks other than the cell
  of the read. `onceObjectReadLet` is its instance at the premise that always holds.

The initializer's refinement (`initRefines`: the call of `_init_c` refines, at every source state,
a run that leaves the state unchanged and returns the stored value) and its silence
(`InitSilent`) are premises: no route proves them for the `_init_c` of a closed term yet.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open OnceColdRuntimeLayer

/--
The once read whose slot has the type `valueType` as a statement, from one run of its call. In a
caller `caller` with `ids.once` resolved to its Clight1 body
`OnceHeaderClight.clight1TypedFunction ids valueType` and the arguments `&c`, `&c_once`, `_init_c`
evaluated to `argumentValues`, when the call of that body on `argumentValues` from `memory`
returns, from every caller continuation, to `caller` with `target` in `temporary` in `callMemory`,
then for every l-value `left` evaluated in `callMemory` and every assignment there of the cast of
`target`, the statement `{ ; t = once(&c, &c_once, _init_c); } left = t;` runs to `skip` with
`target` in `t`.
-/
theorem typedOnceReadStatement_of_call {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {valueType : Clight.CType}
    {memory callMemory : Memory.State} {argumentValues : List Value} {target : Value}
    {calleeTraces : List (clightModel program runtime).Trace}
    {caller : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {slot cell init temporary : Clight.Ident}
    (resolution :
      InternalFunctionExecution.Resolution (clightModel program runtime) locals memory ids.once
        (OnceHeaderClight.typedOnceFunctionType ids valueType)
        (OnceHeaderClight.clight1TypedFunction ids valueType))
    (arguments :
      ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
        (typedOnceReadArguments ids valueType slot cell init)
        (OnceHeaderClight.typedParameterTypes ids valueType) argumentValues)
    (callee :
      ∀ continuation : ClightSemantics.Continuation (clightModel program runtime),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
            argumentValues (.call (some temporary) caller locals temps continuation) memory)
          calleeTraces
          (.executing caller .skip continuation locals (temps.set temporary target) callMemory))
    (left : Clight.Expr) (continuation : ClightSemantics.Continuation (clightModel program runtime))
    {block : (clightModel program runtime).Block} {offset : (clightModel program runtime).Offset}
    {bitfield : (clightModel program runtime).Bitfield} {converted : Value}
    {assigned : Memory.State}
    (lvalue :
      ClightSemantics.EvalLValue (clightModel program runtime) locals
        (temps.set temporary target) callMemory left block offset bitfield)
    (castResult :
      (clightModel program runtime).cast target valueType left.typeOf callMemory = some converted)
    (assignment :
      (clightModel program runtime).assign left.typeOf callMemory block offset bitfield converted
        assigned) :
    ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing caller
          (.sequence (.sequence .skip (typedOnceReadCall ids valueType slot cell init temporary))
            (.assign left (.tempVariable temporary valueType)))
          continuation locals temps memory)
        traces
        (.executing caller .skip continuation locals (temps.set temporary target) assigned) :=
  ⟨_, ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
    (calledFunction := .internal (OnceHeaderClight.clight1TypedFunction ids valueType))
    ⟨resolution.value, rfl, resolution.evaluation temps, arguments, resolution.findFunction, rfl⟩
    (callee _) lvalue castResult assignment⟩

/--
The frame of a cold once read for the continuation: a memory that keeps every block of the locals
`locals` or of `reserved` other than the blocks `slotBlock` and `cellBlock` of the global symbols
`slot` and `cell`, both `reserved` and no local block, keeps the locals and every block of `kept`,
when every block of `kept` is `reserved` and neither of these two blocks.
-/
theorem _root_.CertiLean.CompCert.V318.Concrete.Memory.State.PreservesReservedBlocks.keptCells
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {input : Clight.ProgramInput} {reserved kept : Block → Prop} {memory later : Memory.State}
    {slot cell : Clight.Ident} {slotBlock cellBlock : Block}
    (outside : memory.PreservesReservedBlocks
      (fun block => (LocalBlock locals block ∨ reserved block) ∧ block ≠ slotBlock ∧
        block ≠ cellBlock) later)
    (notReserved : ∀ {block}, LocalBlock locals block → ¬ reserved block)
    (slotSymbol : (Global.ofProgram input).findSymbol slot = some slotBlock)
    (slotReserved : reserved slotBlock)
    (cellSymbol : (Global.ofProgram input).findSymbol cell = some cellBlock)
    (cellReserved : reserved cellBlock)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram input).findSymbol slot ≠ some block ∧
          (Global.ofProgram input).findSymbol cell ≠ some block) :
    memory.PreservesReservedBlocks (fun block => LocalBlock locals block ∨ kept block) later :=
  outside.mono fun block member => member.elim
    (fun isLocal => ⟨Or.inl isLocal, fun equal => notReserved isLocal (equal ▸ slotReserved),
      fun equal => notReserved isLocal (equal ▸ cellReserved)⟩)
    (fun isKept => ⟨Or.inr (keptReserved block isKept),
      fun equal => (keptOutside block isKept).1 (equal ▸ slotSymbol),
      fun equal => (keptOutside block isKept).2 (equal ▸ cellSymbol)⟩)

namespace LocatedRecursiveWith

section OnceColdReadLet

variable
    {base : Runtime.Interface} {program : CheckedProgram}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (extend base program.input (InitRun program base)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (extend base program.input (InitRun program base)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (extend base program.input (InitRun program base))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}

/--
**The once read of a cold or warm cell, from its source call and its cold call.** A once read
`let x := c` (`fap c #[]`, `c` not the current function) at an IR type whose closed-term read is
`once` (`lean_obj_once` for the object types, `lean_uint8_once` to `lean_usize_once`,
`lean_float32_once`, `lean_float_once` for the scalar ones) and whose slot type is `valueType`, in
the concrete model whose runtime is `base` extended by the cold contract with the initializer runs
`InitRun program base`, extends a recursive simulation `LocatedRecursiveWith` of its continuation
`next` at the root frame `⟨kept, rootMemory, returnType⟩` to the `let` at the root frame
`⟨reserved, rootMemory, returnType⟩`, at every invariant, result relation and Clight tail, under
the hypotheses of `LocatedRecursiveWith.onceReadLet` on the emission, the resolution and the
program definition of the once read (at the Clight1 body `OnceHeaderClight.clight1TypedFunction ids
valueType`, which is `OnceHeaderClight.clight1Function ids` at the object pointer type), and when:

* every call of `c` in `primitives` keeps the value of every local variable, returns a value of
  the IR type of the `let`, and, when the source cell `cells c` holds a value, leaves the state
  unchanged and returns that value (`reads`);
* for every call of `c` in `primitives` from a state `state` to `state'` with result `result` while
  the source cell is empty, from every world reached at the read in which the slot and the cell of
  the read are reserved, distinct and cold (the cell unlocked, loading state 0, both writable), the
  call of the once read returns a word related to `result` in a memory that keeps the locals of the
  caller and the blocks of `kept`, with `state'` related to it (`cold`);
* the table `statics` is cold or warm at `reserved` in `rootAllocation` and `rootMemory` against the
  source cells `cells` (`OnceStatics.ColdOrWarm`) and has the entry `(name, slot, cell)`, every block
  of `kept` is `reserved`, and the `let` preserves the invariant (`preserves`).

The source call may change the state: the first read of an object cell runs the initializer, which
allocates. The warm path is `clight1TypedOnceWarm_callReturn`. `onceColdReadLet_of_cold` is the
instance whose calls leave the state unchanged and return one value.
-/
theorem onceReadLet_of_call
    {initBlock : Block}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (cold :
      ∀ (arguments : List SourceValue) (state state' : CertiLean.Runtime.State)
        (result : SourceValue) (allocation : BlockAllocation) (memory : Memory.State)
        (slotBlock cellBlock : Block),
        primitives.call name arguments state state' result → cells name = none →
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
        (∀ {block}, LocalBlock targetLocals block → ¬ reserved block) →
        (Global.ofProgram program.input).findSymbol slot = some slotBlock → reserved slotBlock →
        (Global.ofProgram program.input).findSymbol cell = some cellBlock → reserved cellBlock →
        slotBlock ≠ cellBlock →
        AllocationStateRelation projectionIds
          (fun block => LocalBlock targetLocals block ∨ reserved block) allocation state memory →
        (∀ block, (LocalBlock targetLocals block ∨ reserved block) → memory.validBlock block) →
        OnceCellUnlocked memory cellBlock → memory.load .int32 cellBlock 0 = some (.int 0) →
        memory.validAccess (OnceStatics.slotChunk (statics.value name)) slotBlock 0 .writable = true →
        memory.validAccess .int32 cellBlock 0 .writable = true →
        ∃ target finalAllocation finalMemory,
          allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation result target ∧
          memory.PreservesReservedBlocks (fun block => LocalBlock targetLocals block ∨ kept block)
            finalMemory ∧
          AllocationStateRelation projectionIds
            (fun block => LocalBlock targetLocals block ∨ reserved block) finalAllocation state'
            finalMemory ∧
          ∃ calleeTraces, ∀ (temps : ClightSemantics.TempEnvironment
              (clightModel program (extend base program.input (InitRun program base))))
            (temporary : Clight.Ident)
            (continuation : ClightSemantics.Continuation
              (clightModel program (extend base program.input (InitRun program base)))),
            ClightSemantics.Steps
              (clightModel program (extend base program.input (InitRun program base)))
              (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
              (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
                [.pointer slotBlock Offset.zero, .pointer cellBlock Offset.zero,
                  .pointer initBlock Offset.zero]
                (.call (some temporary) lowered.function targetLocals temps continuation) memory)
              calleeTraces
              (.executing lowered.function .skip continuation targetLocals
                (temps.set temporary target) finalMemory))
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (keptReserved : ∀ block, kept block → reserved block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
          GeneratedValueType result declaration.type ∧
          ∀ filledValue, cells name = some filledValue → state' = state ∧ result = filledValue)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (extend base program.input (InitRun program base)) primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (extend base program.input (InitRun program base)) primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  intro fun {loweringState targetTemps allocation targetMemory sourceState} premises located
      sourceTyped holds rootExtension preserved sourceExecution => by
    change rootMemory.PreservesReservedBlocks reserved targetMemory at preserved
    have keptPremises :
        RootFrame.Premises (some ⟨kept, rootMemory, returnType⟩) targetLocals rootAllocation :=
      ⟨fun block isKept => premises.1 block (keptReserved block isKept),
        fun address below isKept => premises.2.1 address below (keptReserved _ isKept),
        premises.2.2.1,
        fun lookup isKept => premises.2.2.2 lookup (keptReserved _ isKept)⟩
    have notTail : Direct.isTailCall directContext (.let declaration next) = false :=
      isTailCall_let_fap valueShape notCurrent
    obtain ⟨evaluatedState, result, valueStep, nextExecution⟩ :=
      (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
    have callStep :
        EvalLet (Runtime.model primitives) sourceState declaration.type (.fap name #[])
          evaluatedState result := by
      simpa only [valueShape] using valueStep
    have invert :
        ∀ {model : RuntimeModel} {state finalState : model.State} {type : Lean.Expr}
          {arguments : Array (Arg .impure)} {result : model.Value},
          EvalLet model state type (.fap name arguments) finalState result →
            ∃ values, model.call name values state finalState result := by
      intro model state finalState type arguments result evaluation
      cases evaluation with
      | fullApply _ calling => exact ⟨_, calling⟩
    obtain ⟨_, call⟩ := invert callStep
    obtain ⟨readsKept, resultTyped, warmRead⟩ := reads call
    rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
    obtain ⟨destinationBlock, destinationLookup⟩ := located.letTargetLookup destination
    let fresh := LP64ClightContext.freshIdentifierSupply.certificate loweringState valueType
    have nonvoid : surface ≠ .void := by
      rcases Direct.ofImpureType_result_cases surfaceEmission with
        h | h | h | h | h | h | h | h <;> subst h <;> nofun
    obtain ⟨emission, lowering⟩ :=
      typedOnceReadLowering destination valueShape surfaceEmission nonvoid readName slotLowering
        infoRequired callMode referenceMode parameters onceResolution cellIdentifiers
        slotResolution cellResolution initResolution fresh
    have relation := located.entry.invariant.state
    have absent : ∀ identifier ∈ [ids.once, slot, cell, init], targetLocals identifier = none :=
      fun identifier member =>
        ClightSemantics.FunctionEntry1LocalAllocation.elim
          located.entry.invariant.localEntry.functionAllocation
            (·.localAbsent (notLocal identifier member))
    let resolution :=
      typedOnceResolution (runtime := extend base program.input (InitRun program base))
        targetMemory targetLocals namesNodup onceMember (absent _ (by simp))
    obtain ⟨slotBlock, cellBlock, slotSymbol, slotReserved, cellSymbol, cellReserved, unlocked,
        coldOrWarm⟩ :=
      cellsRelated.transport rootExtension preserved _ member
    have arguments :=
      typedOnceReadArguments_evaluation (ids := ids) (valueType := valueType)
        (temps := targetTemps) (memory := targetMemory)
        (absent _ (by simp)) (absent _ (by simp)) (absent _ (by simp)) slotSymbol cellSymbol
        initSymbol
    have notReserved : ∀ {block}, LocalBlock targetLocals block → ¬ reserved block :=
      fun ⟨_, _, lookup⟩ => premises.2.2.2 lookup
    obtain ⟨target, callMemory, laterAllocation, extension, related, laterRelation, localFrame,
        keptFrame, calleeTraces, callee⟩ :
        ∃ target callMemory laterAllocation,
          allocation.Extends laterAllocation ∧ laterAllocation.ValueRelation result target ∧
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            laterAllocation evaluatedState callMemory ∧
          targetMemory.PreservesReservedBlocks (LocalBlock targetLocals) callMemory ∧
          rootMemory.PreservesReservedBlocks kept callMemory ∧
          ∃ calleeTraces, ∀ continuation,
            ClightSemantics.Steps
              (clightModel program (extend base program.input (InitRun program base)))
              (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
              (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
                [.pointer slotBlock Offset.zero, .pointer cellBlock Offset.zero,
                  .pointer initBlock Offset.zero]
                (.call (some fresh.identifier) lowered.function targetLocals targetTemps
                  continuation) targetMemory)
              calleeTraces
              (.executing lowered.function .skip continuation targetLocals
                (targetTemps.set fresh.identifier target) callMemory) := by
      rcases coldOrWarm with ⟨empty, distinct, cellLoad, slotWritable, cellWritable⟩ |
          ⟨filledValue, target, filledCell, cellLoad, slotLoad, related⟩
      · have avoids : allocation.embedding.Avoids reserved :=
          rootExtension.avoids premises.2.1 fun block isReserved =>
            Nat.lt_of_lt_of_le (premises.1 block isReserved) premises.2.2.1
        obtain ⟨target, laterAllocation, callMemory, extension, related, outside, stateRelation,
            calleeTraces, steps⟩ :=
          cold _ sourceState evaluatedState result allocation targetMemory slotBlock cellBlock call
            empty rootExtension preserved
            notReserved slotSymbol slotReserved cellSymbol cellReserved distinct
            { relation.runtime with
              avoidsReserved := fun address below member =>
                member.elim (relation.runtime.avoidsReserved address below)
                  (avoids address below) }
            (fun block member =>
              member.elim (fun ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup)
                fun isReserved => preserved.validBlock (premises.1 block isReserved))
            unlocked cellLoad slotWritable cellWritable
        have localFrame :
            targetMemory.PreservesReservedBlocks (LocalBlock targetLocals) callMemory :=
          outside.mono fun _ isLocal => Or.inl isLocal
        exact ⟨target, callMemory, laterAllocation, extension, related,
          ⟨{ stateRelation with
              avoidsReserved := fun address below member =>
                stateRelation.avoidsReserved address below (Or.inl member) },
            relation.callerLocals.ofPreservesReservedBlocks localFrame
              fun lookup => ⟨_, _, lookup⟩⟩,
          localFrame,
          (preserved.mono keptReserved).trans (outside.mono fun _ isKept => Or.inr isKept),
          calleeTraces, fun continuation => steps targetTemps fresh.identifier continuation⟩
      · obtain ⟨rfl, rfl⟩ := warmRead filledValue filledCell
        have castSelf :
            ∀ later : Memory.State,
              Scalar.cast (Memory.scalarContext program.composites) target valueType valueType
                later = some target :=
          fun _ => Scalar.cast_canonical _
            (resultTyped.canonicalFor surfaceEmission slotLowering related.representation)
        obtain ⟨callMemory, callPreservation, steps⟩ :=
          clight1TypedOnceWarm_callReturn (program := program)
            (runtime := extend base program.input (InitRun program base))
            (slotOffset := Offset.zero) (cellOffset := Offset.zero)
            (initValue := .pointer initBlock Offset.zero)
            (resultTyped.accessMode_slotChunk surfaceEmission slotLowering) separated stateOffset
            (preserved.validBlock (premises.1 _ slotReserved))
            (preserved.validBlock (premises.1 _ cellReserved)) cellLoad slotLoad castSelf
        obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
          relation.preserveTarget callPreservation
        exact ⟨target, callMemory, laterAllocation, extension,
          BlockAllocation.ValueRelation.transport extension related, laterRelation,
          callPreservation.preservesReservedBlocks
            (fun _ ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup),
          RootFrame.Preserves.existing (frame := some ⟨kept, rootMemory, returnType⟩)
            keptPremises (preserved.mono keptReserved) callPreservation,
          _, steps lowered.function fresh.identifier targetLocals targetTemps⟩
    have castSelf :
        ∀ later : Memory.State,
          Scalar.cast (Memory.scalarContext program.composites) target valueType valueType later =
            some target :=
      fun _ => Scalar.cast_canonical _
        (resultTyped.canonicalFor surfaceEmission slotLowering related.representation)
    have byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type :=
      generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
    have destinationType : destination.generatedLocal.binding.type = valueType := by
      have translation :
          ToClight.ofType LP64ClightContext.context surface =
            .ok destination.generatedLocal.binding.type :=
        (congrArg (ToClight.ofType LP64ClightContext.context)
          (Except.ok.inj (destination.typeEmission.symm.trans surfaceEmission))).symm.trans
          destination.generatedLocal.typeTranslation
      exact Except.ok.inj (translation.symm.trans slotLowering)
    obtain ⟨finalMemory, assignResult⟩ :=
      laterRelation.callerLocals.toStoresAvailable.scalar (value := target) byValue
        destinationLookup
    have concreteAssignment :
        Memory.assign program.composites destination.generatedLocal.binding.type callMemory
          destinationBlock
          (clightModel program (extend base program.input (InitRun program base))).zeroOffset
          (clightModel program (extend base program.input (InitRun program base))).fullBitfield
          target finalMemory := by
      simpa [clightModel] using assignResult
    have casted :
        ClightSemantics.CastedValue
          (clightModel program (extend base program.input (InitRun program base)))
          destination.generatedLocal.binding.type target := by
      intro memory
      exact Scalar.cast_canonical (Memory.scalarContext program.composites)
        (resultTyped.canonicalFor destination.typeEmission
          destination.generatedLocal.typeTranslation related.representation)
    let outcome :
        LetCallOutcome program (extend base program.input (InitRun program base)) projectionIds
          targetLocals allocation sourceState evaluatedState targetMemory destination result :=
      { resultValue := target
        laterAllocation
        callMemory
        finalMemory
        block := destinationBlock
        initialRelation := relation
        allocationExtension := extension
        frame := localFrame
        destinationLookup
        assignment := concreteAssignment
        valueRelated := related
        byValue
        casted
        evaluatedRead_eq := readsKept
        finalRelation :=
          laterRelation.writeAssignLocal destinationLookup declaration.fvarId _
            concreteAssignment }
    have labels :
        Clight.StatementList.declaredLabels
          [.sequence (.sequence .skip (typedOnceReadCall ids valueType slot cell init
              fresh.identifier))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier valueType))] = [] := by
      simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
        typedOnceReadCall]
    have evaluatedTyped : SourceStateTyped directContext evaluatedState :=
      fun lookup => sourceTyped ((readsKept _).symm.trans lookup)
    have childLocated := located.afterLetCall notTail emission lowering labels outcome
    have childTyped :
        SourceStateTyped directContext (evaluatedState.write declaration.fvarId result) :=
      evaluatedTyped.writeEmitted destination.localEmission destination.typeEmission resultTyped
    obtain ⟨child⟩ :=
      nextRecursive.elim keptPremises childLocated childTyped (preserves.holds holds valueStep)
        (rootExtension.trans extension)
        (RootFrame.Preserves.assignLocation (frame := some ⟨kept, rootMemory, returnType⟩)
          (assignedMemory := finalMemory) keptPremises keptFrame destinationLookup
          concreteAssignment)
        nextExecution
    have destinationExprType :
        (ToClight.localExpr destination.generatedLocal.binding).typeOf =
          destination.generatedLocal.binding.type := by
      rw [ToClight.localExpr, destination.generatedLocal.kind]
      rfl
    obtain ⟨traces, run⟩ :=
      typedOnceReadStatement_of_call resolution arguments callee
        (ToClight.localExpr destination.generatedLocal.binding)
        (.sequence (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
          executionContinuation)
        (by
          simpa [ToClight.localExpr, destination.generatedLocal.kind] using
            (ClightSemantics.EvalLValue.local
              (temps := targetTemps.set fresh.identifier target)
              (memory := callMemory) destinationLookup))
        (by
          rw [destinationExprType, destinationType]
          exact castSelf _)
        (by
          simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf,
            clightModel] using assignResult)
    exact
      ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
        (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
        (emitBasicBlock_let_singleton notTail emission child.simulation.emission) lowering run
        (by simp)⟩

/--
**The scalar once read of a cold or warm cell, from its cold call.** The statement of
`onceColdReadLet` with, in place of the premises on the cold path and the initializer, the cold
call `cold` itself: from every world reached at the read in which the slot and the cell of the
read are reserved, distinct, and cold (the cell unlocked, loading state 0, both writable), the
call of the once read returns a word related to `value` in a memory that keeps the locals of the
caller and the blocks of `kept`, with the source state related to it. The warm path is the one of
`onceColdReadLet`. A read whose initializer itself reads once cells has such a cold call from the
worlds in which those cells are cold or warm.
-/
theorem onceColdReadLet_of_cold
    {value : SourceValue}
    {initBlock : Block}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (cold :
      ∀ (state : CertiLean.Runtime.State) (allocation : BlockAllocation)
        (memory : Memory.State) (slotBlock cellBlock : Block),
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
        (∀ {block}, LocalBlock targetLocals block → ¬ reserved block) →
        (Global.ofProgram program.input).findSymbol slot = some slotBlock → reserved slotBlock →
        (Global.ofProgram program.input).findSymbol cell = some cellBlock → reserved cellBlock →
        slotBlock ≠ cellBlock →
        AllocationStateRelation projectionIds
          (fun block => LocalBlock targetLocals block ∨ reserved block) allocation state memory →
        (∀ block, (LocalBlock targetLocals block ∨ reserved block) → memory.validBlock block) →
        OnceCellUnlocked memory cellBlock → memory.load .int32 cellBlock 0 = some (.int 0) →
        memory.validAccess (OnceStatics.slotChunk value) slotBlock 0 .writable = true →
        memory.validAccess .int32 cellBlock 0 .writable = true →
        ∃ target finalAllocation finalMemory,
          allocation.Extends finalAllocation ∧ finalAllocation.ValueRelation value target ∧
          memory.PreservesReservedBlocks (fun block => LocalBlock targetLocals block ∨ kept block)
            finalMemory ∧
          AllocationStateRelation projectionIds
            (fun block => LocalBlock targetLocals block ∨ reserved block) finalAllocation state
            finalMemory ∧
          ∃ calleeTraces, ∀ (temps : ClightSemantics.TempEnvironment
              (clightModel program (extend base program.input (InitRun program base))))
            (result : Clight.Ident)
            (continuation : ClightSemantics.Continuation
              (clightModel program (extend base program.input (InitRun program base)))),
            ClightSemantics.Steps
              (clightModel program (extend base program.input (InitRun program base)))
              (Clight1FunctionEntry program (extend base program.input (InitRun program base)))
              (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
                [.pointer slotBlock Offset.zero, .pointer cellBlock Offset.zero,
                  .pointer initBlock Offset.zero]
                (.call (some result) lowered.function targetLocals temps continuation) memory)
              calleeTraces
              (.executing lowered.function .skip continuation targetLocals
                (temps.set result target) finalMemory))
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (stored : statics.value name = value)
    (filled : ∀ filledValue, cells name = some filledValue → filledValue = value)
    (keptReserved : ∀ block, kept block → reserved block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (extend base program.input (InitRun program base)) primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (extend base program.input (InitRun program base)) primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  onceReadLet_of_call valueShape surfaceEmission slotLowering readName notCurrent infoRequired
    callMode referenceMode parameters onceResolution cellIdentifiers slotResolution cellResolution
    initResolution notLocal namesNodup onceMember separated stateOffset initSymbol
    (by
      intro _ _ _ _ allocation memory slotBlock cellBlock call _
      obtain ⟨rfl, rfl⟩ := reads call
      rw [stored]
      exact cold _ allocation memory slotBlock cellBlock)
    cellsRelated member keptReserved
    (fun call => by
      obtain ⟨rfl, rfl⟩ := reads call
      exact ⟨fun _ => rfl, valueTyped,
        fun filledValue filledCell => ⟨rfl, (filled filledValue filledCell).symm⟩⟩)
    preserves nextRecursive

end OnceColdReadLet

/--
**The scalar once read of a cold or warm cell.** A once read `let x := c` (`fap c #[]`, `c` not
the current function) at a scalar IR type, in the concrete model whose runtime is `base` extended
by the cold contract with the initializer runs `InitRun program base`, extends a recursive
simulation `LocatedRecursiveWith` of its continuation `next` at the root frame
`⟨kept, rootMemory, returnType⟩` to the `let` at the root frame `⟨reserved, rootMemory,
returnType⟩`, at every invariant, result relation and Clight tail, for every source value `value`
of the IR type, under the hypotheses of `LocatedRecursiveWith.onceReadLet` on the emission, the
resolution and the program definition of the once read, and when:

* the cold path of the slot chunk of `value` is `coldName` (`scalarColdPaths`), named by the
  external `external`, which the program defines at `ids.onceCold`, not a parameter of the read;
* the global symbol `init` of `_init_c` names the block `initBlock`, at which `clightModel program
  base` finds the internal function `initFunction` without parameters, whose call refines at every
  source state a run that leaves the state unchanged and returns `value` (`initRefines`) and whose
  own execution is silent (`InitSilent`);
* the table `statics` is cold or warm at `reserved` in `rootAllocation` and `rootMemory` against
  the source cells `cells` (`OnceStatics.ColdOrWarm`), has the entry `(name, slot, cell)` with the
  stored value `value`, and a filled source cell of `name` holds `value`;
* every block of `kept` is `reserved` and neither the block of `slot` nor that of `cell`;
* every call of `c` in `primitives` leaves the state unchanged and returns `value` (`reads`), and
  the `let` preserves the invariant (`preserves`).

The step is the call `t = once(&c, &c_once, _init_c);`, on its cold path for a cold cell
(`clight1ScalarOnceCold_callReturn`, which keeps every reserved block but the slot and the cell)
and on its warm path for a warm one (`clight1TypedOnceWarm_callReturn`), followed by `x = t;`.
-/
theorem onceColdReadLet
    {base : Runtime.Interface} {program : CheckedProgram}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (extend base program.input (InitRun program base)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (extend base program.input (InitRun program base)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (extend base program.input (InitRun program base))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName coldName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {value : SourceValue}
    {external : Clight.ExternalFunction}
    {initBlock : Block} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (path : (coldName, OnceStatics.slotChunk value) ∈ scalarColdPaths)
    (named : NamedExternal LP64ClightContext.context coldName external)
    (coldMember :
      (ids.onceCold, .function (.external external
        (OnceHeaderClight.typedParameterTypes ids valueType) valueType
        Clight.defaultCallingConvention)) ∈ program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (initParameters : initFunction.parameters = [])
    (initRefines :
      ∀ state, ClightCallRun program base projectionIds initFunction resultTyped [] state state
        value)
    (initSilent : InitSilent program base initFunction)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (stored : statics.value name = value)
    (filled : ∀ filledValue, cells name = some filledValue → filledValue = value)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram program.input).findSymbol slot ≠ some block ∧
          (Global.ofProgram program.input).findSymbol cell ≠ some block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (extend base program.input (InitRun program base)) primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (extend base program.input (InitRun program base)) primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  onceColdReadLet_of_cold valueShape valueTyped surfaceEmission slotLowering readName notCurrent
    infoRequired callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
    cellResolution initResolution notLocal namesNodup onceMember separated stateOffset initSymbol
    (fun state _ _ _ _ _ _ notReserved slotSymbol slotReserved cellSymbol cellReserved distinct
        relation valid unlocked cellLoad slotWritable cellWritable =>
      let ⟨target, laterAllocation, callMemory, extension, related, outside, _, _, stateRelation,
          steps⟩ :=
        clight1ScalarOnceCold_callReturn (name := name)
          (reserved := fun block => LocalBlock targetLocals block ∨ reserved block)
          (initRefines state) initSilent initParameters initFound valueTyped surfaceEmission
          slotLowering path named namesNodup coldMember separated coldSeparated stateOffset
          slotSymbol cellSymbol (Or.inr slotReserved) (Or.inr cellReserved) distinct relation
          valid unlocked cellLoad slotWritable cellWritable
      ⟨target, laterAllocation, callMemory, extension, related,
        outside.keptCells notReserved slotSymbol slotReserved cellSymbol cellReserved keptReserved
          keptOutside,
        stateRelation, _, fun temps result continuation =>
          steps lowered.function result targetLocals temps continuation⟩)
    cellsRelated member stored filled keptReserved reads preserves nextRecursive

/--
**The object once read of a cold or warm cell, from the warm caller worlds of its initializer.**
The statement of `LocatedRecursiveWith.onceObjectReadLet` when the call of the initializer
`initFunction` refines every run of `initRun` only from the caller worlds that satisfy `warm`
(`ClightCallRunWarm`), and `warm` holds at the reserved blocks of every larger set, at every world
extending `rootAllocation` and at every memory that keeps the `reserved` blocks of `rootMemory`
other than the block of the cell of the read (`warmLater`). The cold path
`clight1OnceCold_callReturn_of_run` runs `_init_c` after the store into the lock word of the cell,
in a world reached from the root frame, so `warm` holds there. Every program, read, table, premise
`warm` and continuation.
-/
theorem onceObjectReadLetWarm
    {base : Runtime.Interface} {program : CheckedProgram}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (extend base program.input (InitRun program base)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (extend base program.input (InitRun program base)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (extend base program.input (InitRun program base))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {external : Clight.ExternalFunction}
    {initBlock : Block} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering :
      ToClight.ofType LP64ClightContext.context surface = .ok (OnceHeaderClight.objectPointerType ids))
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1Function ids))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (coldMember :
      (ids.onceCold, .function (.external external (OnceHeaderClight.parameterTypes ids)
        (OnceHeaderClight.objectPointerType ids) Clight.defaultCallingConvention)) ∈
        program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (initParameters : initFunction.parameters = [])
    (initRefines :
      ∀ {state initialized result}, initRun state initialized result →
        ClightCallRunWarm warm program base projectionIds initFunction resultTyped [] state
          initialized result)
    (warmLater :
      ∀ cellBlock, (Global.ofProgram program.input).findSymbol cell = some cellBlock →
      ∀ (later : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        (∀ block, reserved block → later block) → rootAllocation.Extends allocation →
        rootMemory.PreservesReservedBlocks (fun block => reserved block ∧ block ≠ cellBlock)
          memory →
        warm later allocation memory)
    (initSilent : InitSilent program base initFunction)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result)
    (coldCalls :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        cells name = none →
        CertiLean.Runtime.ClosedConstantRead initRun none state (some result) state' result)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value name))
    (globalsReserved :
      ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier = some block →
        reserved block)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram program.input).findSymbol slot ≠ some block ∧
          (Global.ofProgram program.input).findSymbol cell ≠ some block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
          GeneratedValueType result declaration.type ∧
          ∀ filledValue, cells name = some filledValue → state' = state ∧ result = filledValue)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (extend base program.input (InitRun program base)) primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (extend base program.input (InitRun program base)) primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  onceReadLet_of_call valueShape surfaceEmission slotLowering readName notCurrent infoRequired
    callMode referenceMode parameters onceResolution cellIdentifiers slotResolution cellResolution
    initResolution notLocal namesNodup onceMember separated stateOffset initSymbol
    (fun _ state _ _ allocation memory slotBlock cellBlock call empty rootExtension rootFrame
        notReserved slotSymbol slotReserved cellSymbol cellReserved distinct relation valid
        unlocked cellLoad slotWritable cellWritable => by
      cases coldCalls call empty with
      | initial run mark =>
          have slotWord : memory.validAccess .int64 slotBlock 0 .writable = true := by
            rw [← OnceStatics.slotChunk_of_isObject storedObject]
            exact slotWritable
          have globals :
              ∀ identifier block,
                (Global.ofProgram program.input).findSymbol identifier = some block →
                  LocalBlock targetLocals block ∨ reserved block :=
            fun identifier block symbol => Or.inr (globalsReserved identifier block symbol)
          obtain ⟨target, finalAllocation, stored, extension, related, walkExists, filled⟩ :=
            clight1OnceCold_callReturn_of_run (name := name)
              (reserved := fun block => LocalBlock targetLocals block ∨ reserved block)
              (kept := fun block => LocalBlock targetLocals block ∨ reserved block)
              (after := fun _ _ => True)
              (fun locals temps bodyAllocation bodyMemory locked bodyExtension preservation _
                  bodyRelation bodyValid acquire => by
                have lockedValid :
                    ∀ block, ((LocalBlock targetLocals block ∨ reserved block) ∨
                      LocalBlock locals block) → locked.validBlock block :=
                  fun block member => by
                    unfold Memory.State.validBlock
                    rw [Memory.State.nextBlock_store acquire]
                    exact bodyValid block member
                have lockedFrame :
                    rootMemory.PreservesReservedBlocks
                      (fun block => reserved block ∧ block ≠ cellBlock) locked :=
                  (rootFrame.mono fun _ member => member.1).trans
                    ((preservation.preservesReservedBlocks
                      fun block member => valid block (Or.inr member.1)).trans
                      (Memory.State.PreservesReservedBlocks.store (fun member => member.2 rfl)
                        acquire))
                obtain ⟨target, initialized, finalAllocation, traces, steps, initExtension,
                    frame, initRelation, valueRelated, -⟩ :=
                  initRefines run _ bodyAllocation locked [] (OnceHeaderClight.clight1Function ids)
                    locals temps .stop ids.callTemporary
                    (bodyRelation.storeReserved (Or.inl (Or.inr cellReserved)) acquire)
                    (warmLater cellBlock cellSymbol _ bodyAllocation locked
                      (fun _ member => Or.inl (Or.inr member)) (rootExtension.trans bodyExtension)
                      lockedFrame)
                    lockedValid .nil (by rw [initParameters]; exact .nil)
                exact ⟨target, initialized, finalAllocation, traces, steps, initExtension, frame,
                  initRelation, valueRelated, trivial⟩)
              (fun _ member => member) (Or.inr slotReserved) (Or.inr cellReserved) initSilent
              initFound (initObject run) named namesNodup coldMember separated coldSeparated
              stateOffset slotSymbol cellSymbol distinct relation valid unlocked cellLoad slotWord
              cellWritable
          obtain ⟨walked, walk⟩ := walkExists globals (reach run) _ mark
          obtain ⟨finalMemory, -, -, stateFinal, steps⟩ := filled walked walk
          obtain ⟨stateRelation, outside, -⟩ := stateFinal globals (reach run) _ mark
          exact ⟨target, finalAllocation, finalMemory, extension, related,
            outside.keptCells notReserved slotSymbol slotReserved cellSymbol cellReserved
              keptReserved keptOutside,
            stateRelation, _, fun temps temporary continuation =>
              steps lowered.function temporary targetLocals temps continuation⟩)
    cellsRelated member keptReserved reads preserves nextRecursive

/--
**The object once read of a cold or warm cell.** A once read `let x := c` (`fap c #[]`, `c` not
the current function) at an object IR type whose slot type is the object pointer type of `ids`
(`lean_obj_once`), in the concrete model whose runtime is `base` extended by the cold contract
with the initializer runs `InitRun program base`, extends a recursive simulation
`LocatedRecursiveWith` of its continuation `next` at the root frame `⟨kept, rootMemory,
returnType⟩` to the `let` at the root frame `⟨reserved, rootMemory, returnType⟩`, at every
invariant, result relation and Clight tail, under the hypotheses of `LocatedRecursiveWith.onceReadLet`
on the emission, the resolution and the program definition of the once read, and when:

* `lean_obj_once_cold` is the external `external`, which the program defines at `ids.onceCold`,
  not a parameter of the read;
* the global symbol `init` of `_init_c` names the block `initBlock`, at which `clightModel program
  base` finds the internal function `initFunction` without parameters, whose call refines every
  run of the source initializer `initRun` (`initRefines`), whose own execution is silent
  (`InitSilent`), and every run of `initRun` returns an object (`initObject`) that reaches only
  constructors in the heap after the run (`reach`);
* every call of `c` in `primitives` on an empty source cell is the first read of the cell
  (`ClosedConstantRead initRun none`: the run of the initializer, then `lean_mark_persistent` of its
  result), as in `Runtime.Primitives.withOnceCells` (`coldCalls`);
* the table `statics` is cold or warm at `reserved` in `rootAllocation` and `rootMemory` against
  the source cells `cells` (`OnceStatics.ColdOrWarm`), has the entry `(name, slot, cell)` with an
  object as its stored value (`storedObject`), and every block of a global symbol of the program is
  `reserved` (`globalsReserved`);
* every block of `kept` is `reserved` and neither the block of `slot` nor that of `cell`;
* the calls of `c` satisfy `reads` of `onceReadLet_of_call` (`Runtime.Primitives.withOnceCells_reads`
  gives it), and the `let` preserves the invariant (`preserves`).

The step is the call `t = lean_obj_once(&c, &c_once, _init_c);`, on its cold path for a cold cell
(`clight1OnceCold_callReturn`, which keeps every reserved block but the slot and the cell and
relates the state after the mark) and on its warm path for a warm one, followed by `x = t;`. It
is `onceObjectReadLetWarm` at the premise on the caller worlds that always holds.
-/
theorem onceObjectReadLet
    {base : Runtime.Interface} {program : CheckedProgram}
    {invariant : Option (Runtime.State → Prop)}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (extend base program.input (InitRun program base)))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (extend base program.input (InitRun program base)))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (extend base program.input (InitRun program base))) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {reserved kept : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {external : Clight.ExternalFunction}
    {initBlock : Block} {initFunction : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop}
    {statics : OnceStatics} {cells : Name → Option SourceValue}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering :
      ToClight.ofType LP64ClightContext.context surface = .ok (OnceHeaderClight.objectPointerType ids))
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1Function ids))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (named : NamedExternal LP64ClightContext.context "lean_obj_once_cold" external)
    (coldMember :
      (ids.onceCold, .function (.external external (OnceHeaderClight.parameterTypes ids)
        (OnceHeaderClight.objectPointerType ids) Clight.defaultCallingConvention)) ∈
        program.input.definitions)
    (coldSeparated : ids.onceCold ∉ [ids.slotParameter, ids.cellParameter, ids.initParameter])
    (initSymbol : (Global.ofProgram program.input).findSymbol init = some initBlock)
    (initFound :
      (clightModel program base).findFunction (.pointer initBlock Offset.zero) =
        some (.internal initFunction))
    (initParameters : initFunction.parameters = [])
    (initRefines :
      ∀ {state initialized result}, initRun state initialized result →
        ClightCallRun program base projectionIds initFunction resultTyped [] state initialized
          result)
    (initSilent : InitSilent program base initFunction)
    (initObject :
      ∀ {state initialized result}, initRun state initialized result →
        CertiLean.Runtime.Value.IsObject result)
    (reach :
      ∀ {state initialized result}, initRun state initialized result →
        ConstructorReach initialized.heap result)
    (coldCalls :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        cells name = none →
        CertiLean.Runtime.ClosedConstantRead initRun none state (some result) state' result)
    (cellsRelated : statics.ColdOrWarm program.input cells reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (storedObject : CertiLean.Runtime.Value.IsObject (statics.value name))
    (globalsReserved :
      ∀ identifier block, (Global.ofProgram program.input).findSymbol identifier = some block →
        reserved block)
    (keptReserved : ∀ block, kept block → reserved block)
    (keptOutside :
      ∀ block, kept block →
        (Global.ofProgram program.input).findSymbol slot ≠ some block ∧
          (Global.ofProgram program.input).findSymbol cell ≠ some block)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
          GeneratedValueType result declaration.type ∧
          ∀ filledValue, cells name = some filledValue → state' = state ∧ result = filledValue)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨kept, rootMemory, returnType⟩) invariant program
        (extend base program.input (InitRun program base)) primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program
      (extend base program.input (InitRun program base)) primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  onceObjectReadLetWarm (warm := fun _ _ _ => True) valueShape surfaceEmission slotLowering
    readName notCurrent infoRequired callMode referenceMode parameters onceResolution
    cellIdentifiers slotResolution cellResolution initResolution notLocal namesNodup onceMember
    separated stateOffset named coldMember coldSeparated initSymbol initFound initParameters
    (fun run => ClightCallRun.warm _ (initRefines run)) (fun _ _ _ _ _ _ _ _ => trivial)
    initSilent initObject reach coldCalls cellsRelated member storedObject globalsReserved
    keptReserved keptOutside reads preserves nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
