/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.Ground
import LeanCodegen.Simulation.Concrete.Call.Let
import LeanCodegen.Simulation.Concrete.Closure.Setter

/-!
# The ground read step `x = (lean_object *)(g);`

A `let x := g` whose value is the full application, without arguments, of a simple ground
declaration `g` (`fap g #[]`) is emitted as the read of the pointer global of `g`. This module
gives the inversion of that emission and lowering, and the step lemma at
`LocatedRecursiveWith`.

* `groundReadLowering`: in the simple-ground reference mode, `Direct.emitLet` gives the single
  assignment `x = ((lean_object *)(g));`, which lowers without setup to
  `x = (lean_object *)(g);` (`groundReadExpression`).
* `evalGroundReadExpression`: that expression evaluates to the pointer that the block of `g`
  holds at offset 0.
* `LetAssignmentExecution`: one same-world assignment `x = e;` of a `let` to its generated local,
  with its three Clight steps (`steps`), the read of `x` after it (`capturedRead`,
  `afterCapturedReads`) and the advance of a located entry of the `let` to one of its
  continuation (`afterLocated`). `LetAssignmentExecution.groundRead` builds it for the ground
  read, with the source value `.heap address`.
* `RootFrame.StaticsPlaced`: the table of ground statics is placed at the root of a frame
  (`GroundStatics.Placed` at `some`, the empty table at `none`); `RootFrame.StaticsPlaced.entry`
  reads an entry in every later world and preserving memory.
* `LocatedRecursiveWith.groundReadLet`: the ground read extends a recursive simulation of the
  continuation to the `let`, at every root frame, invariant, result relation and Clight tail.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The Clight value `(lean_object *)(g)` of the read of the ground static whose Clight
identifier is `identifier`: the cast to `lean_object *` of the variable `identifier` of type
`lean_object *`. -/
def groundReadExpression (identifier : Clight.Ident) : Clight.Expr :=
  .cast (.variable identifier (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)

/-- The Surface C value `((lean_object *)(g))` emitted for the read of the simple ground static
`g`. -/
def groundReadSurfaceValue (cName : String) : Surface.Expr :=
  .parenthesized (.cast .leanObjectPointer (.parenthesized (.global cName .leanObjectPointer)))

/--
The emission of `let x := g` (`fap g #[]`), where `g` is a function of the direct context with no
parameters, the ordinary call mode and the simple-ground reference mode, at an object type, is the
single assignment `x = ((lean_object *)(g));`, and at the LP64 context, where the C name of `g`
resolves to `identifier`, that assignment lowers without setup and without changing the lowering
state to `x = (lean_object *)(g);` on the generated local of `x`.
-/
theorem groundReadLowering
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    (valueShape : declaration.value = .fap name #[])
    (objectType : Direct.isObjectType declaration.type = true)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .simpleGround)
    (parameters : info.signature.params = #[])
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier) :
    Direct.emitLet directContext declaration =
        .ok [scalarLiteralSurfaceStatement destination (groundReadSurfaceValue info.cName)] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarLiteralSurfaceStatement destination (groundReadSurfaceValue info.cName))).run
          loweringState =
        .ok
          (.sequence .skip
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (groundReadExpression identifier)),
            loweringState) := by
  have surfaceType : Direct.ofImpureType declaration.type = .ok .leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type objectType
  have destinationSurfaceType : destination.destinationSurfaceType = .leanObjectPointer :=
    Except.ok.inj (destination.typeEmission.symm.trans surfaceType)
  have reference :
      Direct.leanFunctionReference info declaration.type = .ok (groundReadSurfaceValue info.cName) := by
    unfold Direct.leanFunctionReference
    rw [surfaceType]
    simp only [referenceMode]
    rfl
  have full :
      Direct.emitFullApplication directContext declaration name #[] =
        .ok [scalarLiteralSurfaceStatement destination (groundReadSurfaceValue info.cName)] := by
    simp only [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq,
        infoRequired, Direct.emitArgs, parameters, callMode,
      reference, Direct.assignment, surfaceType, scalarLiteralSurfaceStatement,
      destinationSurfaceType, Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  refine ⟨?_, ?_⟩
  · unfold Direct.emitLet
    rw [surfaceType]
    simp only [valueShape]
    exact full
  · have leftLowering :=
      SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
        destination.generatedLocal.binding (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType destination.generatedLocal.resolves
        destination.generatedLocal.kind
    have rightLowering :
        (ToClight.lowerExpr LP64ClightContext.context (groundReadSurfaceValue info.cName)).run
            loweringState =
          .ok ({ setup := [], value := groundReadExpression identifier }, loweringState) := by
      have decay :
          ToClight.decayArray
              (.variable identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) =
            .variable identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) := rfl
      simp [groundReadSurfaceValue, groundReadExpression, ToClight.lowerExpr,
        ToClight.resolveIdentifier, identifierResolution, decay,
        RuntimeHeaderClight.ofType_leanObjectPointer, Bind.bind, Pure.pure, Except.bind,
        Except.pure, StateT.bind, StateT.lift, StateT.pure, StateT.run, liftM,
        MonadLiftT.monadLift, MonadLift.monadLift]
    simpa [scalarLiteralSurfaceStatement, ToClight.assignLValue] using
      ToClight.lower_assignment_no_setup LP64ClightContext.context loweringState loweringState
        loweringState _ _ _ _ leftLowering rightLowering

/-- In the concrete Clight model, the `lean_object *` variable at `block` dereferences, at
offset 0, to the 64-bit word that `memory` holds there. -/
theorem dereference_objectPointer_of_load
    {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}
    {block : Block} {value : Value}
    (load : memory.load .int64 block 0 = some value) :
    (clightModel program runtime).dereference
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield value := by
  show Memory.dereferenceLocation _ memory block Offset.zero .full = some value
  have access :
      accessMode (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) =
        .byValue .int64 := rfl
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq, access]
  exact load

/-- In the concrete Clight model of `program`, the read `(lean_object *)(g)` of a variable `g`
that is no local and whose symbol is `block` evaluates, in a memory whose 64-bit word at offset 0
of `block` is the pointer to offset 0 of `target`, to that pointer. -/
theorem evalGroundReadExpression
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State} {identifier : Clight.Ident} {block target : Block}
    (absent : targetLocals identifier = none)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (load : memory.load .int64 block 0 = some (.pointer target (Offset.ofInt 0))) :
    ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps memory
      (groundReadExpression identifier) (.pointer target (Offset.ofInt 0)) :=
  .cast (.lvalue (.global absent symbol) (dereference_objectPointer_of_load load))
    (Closure.cast_objectPointer_self (.inl ⟨_, _, rfl⟩))

/--
A same-world assignment `x = e;` of the `let` `declaration` to its generated local
`destination`, from the Clight locals `targetLocals`, temporaries `targetTemps` and memory
`initialMemory`: `e` (`rightExpression`) evaluates to `rightValue`, whose cast to the type of the
local is `converted`; the local has the block `block`; the store of `converted` into it gives
`finalMemory`; `converted` is in the canonical representation of the local's by-value type and is
related to the source value `sourceValue` in the unchanged world `allocation`.
-/
structure LetAssignmentExecution
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    (rightExpression : Clight.Expr)
    (sourceValue : Runtime.Value) : Type where
  rightValue : Value
  evaluateRight :
    ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps initialMemory
      rightExpression rightValue
  converted : Value
  cast :
    (clightModel program runtime).cast rightValue rightExpression.typeOf
        destination.generatedLocal.binding.type initialMemory =
      some converted
  block : Block
  destinationLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  finalMemory : Memory.State
  assignment :
    (clightModel program runtime).assign destination.generatedLocal.binding.type initialMemory
      block (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
      converted finalMemory
  casted :
    ClightSemantics.CastedValue (clightModel program runtime)
      destination.generatedLocal.binding.type converted
  valueRelated : allocation.ValueRelation sourceValue converted

namespace LetAssignmentExecution

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
    {rightExpression : Clight.Expr}
    {sourceValue : Runtime.Value}

/-- The statement `{ ; x = e; }` of a same-world assignment runs in three silent Clight steps
to `skip` at the final memory, under every continuation. -/
theorem steps
    (execution :
      LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination rightExpression sourceValue)
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    ClightSemantics.Steps (clightModel program runtime) functionEntry
      (.executing function
        (.sequence .skip
          (.assign (ToClight.localExpr destination.generatedLocal.binding) rightExpression))
        continuation targetLocals targetTemps initialMemory)
      [(clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace,
        (clightModel program runtime).emptyTrace]
      (.executing function .skip continuation targetLocals targetTemps execution.finalMemory) := by
  have left :
      ClightSemantics.EvalLValue (clightModel program runtime) targetLocals targetTemps
        initialMemory (ToClight.localExpr destination.generatedLocal.binding) execution.block
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      (ClightSemantics.EvalLValue.local (temps := targetTemps) (memory := initialMemory)
        execution.destinationLookup)
  have cast :
      (clightModel program runtime).cast execution.rightValue rightExpression.typeOf
          (ToClight.localExpr destination.generatedLocal.binding).typeOf initialMemory =
        some execution.converted := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf] using
      execution.cast
  have store :
      (clightModel program runtime).assign
          (ToClight.localExpr destination.generatedLocal.binding).typeOf initialMemory
          execution.block (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield execution.converted execution.finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf] using
      execution.assignment
  clight_steps [left, execution.evaluateRight, cast, store]

/-- After a same-world assignment, the bound variable `x` is read through its generated Clight
local at the final memory. -/
noncomputable def capturedRead
    (execution :
      LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination rightExpression sourceValue) :
    AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
      targetTemps allocation execution.finalMemory declaration.fvarId sourceValue := by
  have byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type :=
    generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
  have readback :=
    (byValueAssignment program runtime).byValueReadback byValue execution.casted
      execution.assignment
  exact {
    sourceName := Direct.binderName declaration.binderName
    sourceSurfaceType := destination.destinationSurfaceType
    sourceBinding := destination.generatedLocal.binding
    readBlock := execution.block
    targetValue := execution.converted
    argumentEmission := destination.localEmission
    sourceBindingLookup := destination.generatedLocal.resolves
    sourceTypeTranslation := destination.generatedLocal.typeTranslation
    sourceKind := destination.generatedLocal.kind
    sourceLocalLookup := execution.destinationLookup
    valueRelated := execution.valueRelated
    targetObjectCasted := fun _ => execution.casted
    evaluation := by
      rw [RuntimeRefinement.generatedLocal_decay_of_impureType destination.generatedLocal
        destination.typeEmission]
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        (ClightSemantics.EvalExpr.lvalue (.local execution.destinationLookup)
          (by simpa only [Clight.Expr.typeOf] using readback) :
          ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps
            execution.finalMemory
            (.variable destination.generatedLocal.binding.identifier
              destination.generatedLocal.binding.type)
            execution.converted)
  }

/-- A same-world assignment keeps every lexical read of the enclosing scope (its block is no
other local's) and adds the read of the bound variable. -/
noncomputable def afterCapturedReads
    {sourceState : Runtime.State}
    (execution :
      LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination rightExpression sourceValue)
    (scope : Scope)
    (binderFresh : scope.Fresh declaration.fvarId)
    (variableNamesAccounted : VariableNamesAccounted scope)
    (loweringIdentifiers : loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (localNamesInjective : LocalNamesInjective directContext)
    (localBlocksInjective : targetLocals.BlocksInjective)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState targetLocals
        targetTemps allocation initialMemory sourceState) :
    ScopedCapturedReadBoundary program runtime directContext (scope.addVariable declaration.fvarId)
      loweringState targetLocals targetTemps allocation execution.finalMemory
      (sourceState.write declaration.fvarId sourceValue) := by
  have store :
      Memory.assign program.composites destination.generatedLocal.binding.type initialMemory
        execution.block (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield execution.converted execution.finalMemory := by
    simpa [clightModel] using execution.assignment
  let kept :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState targetLocals
        targetTemps allocation execution.finalMemory sourceState :=
    reads.ofDistinctBlockAssignment (assignment := store) (by
      intro other otherValue inScope sourceRead blocks_eq
      let read := reads.capture inScope sourceRead
      have other_ne : other ≠ declaration.fvarId := fun other_eq =>
        binderFresh.name_ne (variableNamesAccounted other inScope) (congrArg FVarId.name other_eq)
      exact
        ToClight.Context.SourceIdentifiersInjective.identifiers_ne
          LP64ClightContext.sourceIdentifiersInjective
          (localNamesInjective destination.localEmission read.argumentEmission (Ne.symm other_ne))
          (loweringIdentifiers destination.generatedLocal.resolves)
          (loweringIdentifiers read.sourceBindingLookup)
          (localBlocksInjective execution.destinationLookup read.sourceLocalLookup blocks_eq))
  exact {
    capture := by
      intro other otherValue inScope sourceRead
      change other = declaration.fvarId ∨ scope.variables other at inScope
      by_cases other_eq : other = declaration.fvarId
      · subst other
        have value_eq : otherValue = sourceValue :=
          Option.some.inj (by
            simpa [Runtime.State.write, Runtime.State.read] using sourceRead.symm)
        subst otherValue
        exact execution.capturedRead
      · have earlier := inScope.resolve_left other_eq
        rw [Runtime.State.read_write_of_name_ne sourceState declaration.fvarId other sourceValue
          (binderFresh.name_ne (variableNamesAccounted other earlier))] at sourceRead
        exact kept.capture earlier sourceRead
  }

/--
A same-world assignment `x = e;` that is the whole emitted and lowered prefix of a non-tail
`let x := v; next` advances the located entry of the `let` to a located entry of `next`, at the
source state with `x` bound to `sourceValue` and at the memory after the store.
-/
theorem afterLocated
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {surfaceValue : Surface.Expr}
    (execution :
      LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination rightExpression sourceValue)
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals targetTemps
        allocation initialMemory sourceJoins sourceState (.let declaration next) clightTail root)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (emission :
      Direct.emitLet directContext declaration =
        .ok [scalarLiteralSurfaceStatement destination surfaceValue])
    (lowering :
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarLiteralSurfaceStatement destination surfaceValue)).run loweringState =
        .ok (.sequence .skip
          (.assign (ToClight.localExpr destination.generatedLocal.binding) rightExpression),
          loweringState)) :
    LocatedEntryRelation program runtime projectionIds directContext function
      functionStringTable functionContinuation loweringState targetLocals targetTemps allocation
      execution.finalMemory sourceJoins (sourceState.write declaration.fvarId sourceValue) next
      clightTail root := by
  obtain ⟨surfacePrefix, childSurface, prefixEmission, childEmission, parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape := Except.ok.inj (prefixEmission.symm.trans emission)
  subst surfacePrefix
  have prefixLowering := SemanticBridge.lowerStatements_singleton lowering
  have invariant := located.entry.invariant
  rcases invariant.lexicalEntry with ⟨lexicalEntry⟩
  have binderFresh : lexicalEntry.scope.Fresh declaration.fvarId := by
    cases lexicalEntry.ready with
    | letDecl valueReady fresh nextReady => exact fresh
  have store :
      Memory.assign program.composites destination.generatedLocal.binding.type initialMemory
        execution.block (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield execution.converted execution.finalMemory := by
    simpa [clightModel] using execution.assignment
  have childInvariant :=
    invariant.afterTargetStep rfl
      (invariant.state.writeAssignLocal execution.destinationLookup declaration.fvarId
        sourceValue store)
      (lexicalEntry.letNext rfl destination
        (execution.afterCapturedReads lexicalEntry.scope binderFresh
          lexicalEntry.variableNamesAccounted invariant.localEntry.loweringIdentifiers
          invariant.localEntry.localNamesInjective invariant.localEntry.localBlocksInjective
          lexicalEntry.capturedReads))
      invariant.returnsReady.letDecl_next
      (invariant.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next = .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  have noLabels :
      Clight.StatementList.declaredLabels
        [.sequence .skip
          (.assign (ToClight.localExpr destination.generatedLocal.binding) rightExpression)] =
        [] := by
    simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels]
  rcases region.afterPrefix parentEmission childEmission childJoinEmission prefixLowering
      noLabels with ⟨childRegion⟩
  exact {
    entry := {
      invariant := childInvariant
      checkedLowering :=
        located.entry.checkedLowering.afterPrefix parentEmission childEmission prefixLowering
      declaredLocals :=
        DeclaredLocals.letNext located.entry.declaredLocals (by simp [notTail])
    }
    codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩
  }

/--
The ground read `x = (lean_object *)(g);` of a `let x := v` of object type is a same-world
assignment with the source value `.heap address`, when the generated function relation holds,
the local `x` has the block `destinationBlock`, `g` is no local and names the block `block`, and
`block` holds at offset 0 the pointer to offset 0 of the block of the allocated source address
`address`.
-/
theorem groundRead
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {sourceState : Runtime.State}
    {identifier : Clight.Ident}
    {block destinationBlock : Block}
    {address : SourceAddress}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState initialMemory)
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    (objectType : Direct.isObjectType declaration.type = true)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type))
    (absent : targetLocals identifier = none)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (allocated : address < allocation.sourceNext)
    (load :
      initialMemory.load .int64 block 0 =
        some (.pointer (allocation.embedding.toBlock address) (Offset.ofInt 0))) :
    Nonempty
      (LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination (groundReadExpression identifier) (.heap address)) := by
  have byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type :=
    generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
  have destinationType := letObjectDestinationType destination objectType
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar
      (value := .pointer (allocation.embedding.toBlock address) (Offset.ofInt 0)) byValue
      destinationLookup
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type
        (.pointer (allocation.embedding.toBlock address) (Offset.ofInt 0)) := by
    intro memory
    rw [destinationType]
    exact Closure.cast_objectPointer_self (.inl ⟨_, _, rfl⟩)
  exact ⟨{
    rightValue := .pointer (allocation.embedding.toBlock address) (Offset.ofInt 0)
    evaluateRight := evalGroundReadExpression absent symbol load
    converted := .pointer (allocation.embedding.toBlock address) (Offset.ofInt 0)
    cast := by
      have typeOf : (groundReadExpression identifier).typeOf =
          destination.generatedLocal.binding.type := by
        rw [destinationType]
        rfl
      rw [typeOf]
      exact casted initialMemory
    block := destinationBlock
    destinationLookup := destinationLookup
    finalMemory := finalMemory
    assignment := assignment
    casted := casted
    valueRelated := EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩
  }⟩

end LetAssignmentExecution

/--
`RootFrame.StaticsPlaced frame input statics rootAllocation`: at `some ⟨reserved, rootMemory, _⟩`,
the table `statics` is placed in `rootMemory` at `reserved` blocks in the world `rootAllocation`
(`GroundStatics.Placed`); at `none`, where no root memory is fixed, the table is empty.
-/
def RootFrame.StaticsPlaced (frame : Option RootFrame) (input : Clight.ProgramInput)
    (statics : GroundStatics) (rootAllocation : BlockAllocation) : Prop :=
  match frame with
  | none => statics.pointers = []
  | some ⟨reserved, rootMemory, _⟩ => statics.Placed input reserved rootAllocation rootMemory

/-- A table placed at the root of `frame` stays readable in every world that the root world
extends and every memory that preserves the frame: the identifier of each entry names a block
that holds, at offset 0, the pointer to the block of the allocated address of the entry's name. -/
theorem RootFrame.StaticsPlaced.entry {frame : Option RootFrame} {input : Clight.ProgramInput}
    {statics : GroundStatics} {rootAllocation allocation : BlockAllocation}
    {memory : Memory.State} {name : Name} {identifier : Clight.Ident}
    (placed : RootFrame.StaticsPlaced frame input statics rootAllocation)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame memory)
    (member : (name, identifier) ∈ statics.pointers) :
    ∃ block, (Global.ofProgram input).findSymbol identifier = some block ∧
      statics.address name < allocation.sourceNext ∧
      memory.load .int64 block 0 =
        some (.pointer (allocation.embedding.toBlock (statics.address name)) (Offset.ofInt 0)) := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · change statics.pointers = [] at placed
    rw [placed] at member
    cases member
  · obtain ⟨block, symbol, _, allocated, load⟩ :=
      GroundStatics.Placed.transport placed extension preserved _ member
    exact ⟨block, symbol, allocated, load⟩

namespace LocatedRecursiveWith

variable
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}

/--
A ground read `let x := g` (`fap g #[]`, object type, `g` not the current function) extends a
recursive simulation `LocatedRecursiveWith` of its continuation `next` at every root frame,
invariant, result relation and Clight tail to the `let`, when:
the emitter's entry `info` of `g` is an ordinary simple-ground reference without parameters,
whose C name resolves to the Clight identifier `identifier`; `identifier` is no parameter or
variable of the lowered function; `(g, identifier)` is an entry of the table `statics`, placed at
the root of the frame (`RootFrame.StaticsPlaced`); every call of `g` in `primitives` leaves the
state unchanged and returns the address of `g` in `statics` (`reads`, as under
`Primitives.withGroundStatics`, `GroundStatics.withGroundStatics_call`); and the `let` preserves
the invariant (`preserves`). The step is the assignment `x = (lean_object *)(g);` of the pointer
that the block of `identifier` holds; it writes only the block of `x`, which is not reserved.
-/
theorem groundReadLet
    {statics : GroundStatics}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    (valueShape : declaration.value = .fap name #[])
    (objectType : Direct.isObjectType declaration.type = true)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .simpleGround)
    (parameters : info.signature.params = #[])
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : RootFrame.StaticsPlaced frame program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = .heap (statics.address name))
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  intro fun {_ targetTemps _ _ sourceState} premises located sourceTyped holds rootExtension
      preserved sourceExecution => by
    have notTail : Direct.isTailCall directContext (.let declaration next) = false :=
      isTailCall_let_fap valueShape notCurrent
    obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
      (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
    have callStep :
        EvalLet (Runtime.model primitives) sourceState declaration.type (.fap name #[])
          evaluatedState value := by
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
    obtain ⟨evaluated_eq, value_eq⟩ := reads call
    subst evaluatedState
    subst value
    rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
    obtain ⟨destinationBlock, destinationLookup⟩ := located.letTargetLookup destination
    obtain ⟨emission, lowering⟩ :=
      groundReadLowering destination valueShape objectType infoRequired callMode referenceMode
        parameters identifierResolution
    obtain ⟨block, symbol, allocated, load⟩ := placed.entry rootExtension preserved member
    obtain ⟨execution⟩ :=
      LetAssignmentExecution.groundRead (targetTemps := targetTemps) located.entry.invariant.state
        destination objectType destinationLookup
        (ClightSemantics.FunctionEntry1LocalAllocation.localAbsent
          located.entry.invariant.localEntry.functionAllocation notLocal)
        symbol allocated load
    have childTyped :
        SourceStateTyped directContext
          (sourceState.write declaration.fvarId (.heap (statics.address name))) :=
      sourceTyped.writeEmitted destination.localEmission destination.typeEmission
        (.heap (statics.address name) declaration.type
          (Direct.ofImpureType_of_isObjectType declaration.type objectType))
    obtain ⟨child⟩ :=
      nextRecursive.elim premises (execution.afterLocated located notTail emission lowering)
        childTyped (preserves.holds holds valueStep) rootExtension
        (preserved.assignLocation premises execution.destinationLookup execution.assignment)
        nextExecution
    let resources :=
      RecursiveSimulation.BasicBlockSuccessor.Resources.singleStatement child.simulation
        (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
        (emitBasicBlock_let_singleton notTail emission child.simulation.emission) lowering
        (execution.steps (functionEntry := Clight1FunctionEntry program runtime) lowered.function
          (.sequence (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
            executionContinuation))
        (by simp) (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child)
    exact ⟨{
      simulation := resources.toSimulation
      derivation := .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

end LocatedRecursiveWith

end LeanCodegen.CompCert.V318.Concrete.Runtime
