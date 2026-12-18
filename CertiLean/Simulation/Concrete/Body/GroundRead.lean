/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.Simulation.Concrete.Call.Let
import CertiLean.Simulation.Concrete.Closure.Setter

/-!
# The ground read step `x = (lean_object *)(g);`

A `let x := g` whose value is the full application, without arguments, of a simple ground
declaration `g` (`fap g #[]`) is emitted as the read of the pointer global of `g`; that of an
ordinary declaration `g` with no parameter at an object type, as the read `x = g;` of its
`lean_object *` global, which the module initializer sets. This module is
step A3 of the closed-constants design: the inversion of that emission and lowering, and the step
lemma at `LocatedRecursiveWith`.

* `groundReadLowering`: in the simple-ground reference mode, `Direct.emitLet` gives the single
  assignment `x = ((lean_object *)(g));`, which lowers without setup to
  `x = (lean_object *)(g);` (`groundReadExpression`); in the ordinary mode, `x = g;`.
* `evalGroundReadExpression`: that expression evaluates to the word, a pointer or a 64-bit
  integer, that the block of `g` holds at offset 0.
* `LetAssignmentExecution`: one same-world assignment `x = e;` of a `let` to its generated local,
  with its three Clight steps (`steps`), the read of `x` after it (`capturedRead`,
  `afterCapturedReads`) and the advance of a located entry of the `let` to one of its
  continuation (`afterLocated`). `LetAssignmentExecution.groundRead` builds it for the ground
  read, with a source value that is a tagged scalar or a heap address and a related word.
* `RootFrame.StaticsPlaced`: the table of statics is placed at the root of a frame
  (`StaticValues.Placed` at `some`, the empty table at `none`); `RootFrame.StaticsPlaced.entry`
  reads an entry in every later world and preserving memory.
* `LocatedRecursiveWith.groundReadLetStep_entryPremise`: the ground read extends a recursive
  simulation of the continuation at a fact and an entry premise to the `let`, at every root frame,
  pair of facts, result relation and Clight tail, when the store of the read word keeps the
  premise and the `let` takes the fact at the `let` to the fact at the continuation;
  `LocatedRecursiveWith.groundReadLet` is its instance at the premise `True` and one fact.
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

/-- The Clight value of the read of the global whose Clight identifier is `identifier`, a
variable of type `lean_object *`, in the reference mode `mode`: `(lean_object *)(g)`, its cast to
`lean_object *`, in the simple-ground mode, and the variable `g` itself in the other modes. -/
def groundReadExpression (mode : Direct.ReferenceMode) (identifier : Clight.Ident) : Clight.Expr :=
  match mode with
  | .simpleGround =>
      .cast (.variable identifier (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  | _ => .variable identifier (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)

/-- The Surface C value emitted for the read of the global `g` of a declaration with no parameter
at an object type in the reference mode `mode` (`Direct.leanFunctionReference`):
`((lean_object *)(g))` in the simple-ground mode, and `g` in the other modes. -/
def groundReadSurfaceValue (mode : Direct.ReferenceMode) (cName : String) : Surface.Expr :=
  match mode with
  | .simpleGround =>
      .parenthesized (.cast .leanObjectPointer (.parenthesized (.global cName .leanObjectPointer)))
  | _ => .global cName .leanObjectPointer

/--
The emission of `let x := g` (`fap g #[]`), where `g` is a function of the direct context with no
parameters, the ordinary call mode and a reference mode other than `closedTerm`, at an object type,
is the single assignment `x = ((lean_object *)(g));` in the simple-ground mode and `x = g;` in the
ordinary mode (`groundReadSurfaceValue`), and at the LP64 context, where the C name of `g`
resolves to `identifier`, that assignment lowers without setup and without changing the lowering
state to `x = (lean_object *)(g);`, or `x = g;`, on the generated local of `x`
(`groundReadExpression`).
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
    (referenceMode : info.referenceMode ≠ .closedTerm)
    (parameters : info.signature.params = #[])
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier) :
    Direct.emitLet directContext declaration =
        .ok [scalarLiteralSurfaceStatement destination
          (groundReadSurfaceValue info.referenceMode info.cName)] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarLiteralSurfaceStatement destination
            (groundReadSurfaceValue info.referenceMode info.cName))).run
          loweringState =
        .ok
          (.sequence .skip
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (groundReadExpression info.referenceMode identifier)),
            loweringState) := by
  have surfaceType : Direct.ofImpureType declaration.type = .ok .leanObjectPointer :=
    Direct.ofImpureType_of_isObjectType declaration.type objectType
  have destinationSurfaceType : destination.destinationSurfaceType = .leanObjectPointer :=
    Except.ok.inj (destination.typeEmission.symm.trans surfaceType)
  have mode : info.referenceMode = .simpleGround ∨ info.referenceMode = .ordinary := by
    cases equal : info.referenceMode
    · exact .inr rfl
    · exact .inl rfl
    · exact absurd equal referenceMode
  have reference :
      Direct.leanFunctionReference info declaration.type =
        .ok (groundReadSurfaceValue info.referenceMode info.cName) := by
    unfold Direct.leanFunctionReference
    rw [surfaceType]
    rcases mode with mode | mode <;> simp only [mode, parameters] <;> rfl
  have full :
      Direct.emitFullApplication directContext declaration name #[] =
        .ok [scalarLiteralSurfaceStatement destination
          (groundReadSurfaceValue info.referenceMode info.cName)] := by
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
        (ToClight.lowerExpr LP64ClightContext.context
            (groundReadSurfaceValue info.referenceMode info.cName)).run loweringState =
          .ok ({ setup := [], value := groundReadExpression info.referenceMode identifier },
            loweringState) := by
      have decay :
          ToClight.decayArray
              (.variable identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) =
            .variable identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) := rfl
      rcases mode with mode | mode <;> rw [mode] <;>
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

/-- In the concrete Clight model of `program`, the read `(lean_object *)(g)` or `g`
(`groundReadExpression` in the reference mode `mode`) of a variable `g` that is no local and whose
symbol is `block` evaluates, in a memory whose 64-bit word at offset 0 of `block` is `word`, a
pointer or a 64-bit integer (`shape`), to `word`. -/
theorem evalGroundReadExpression {mode : Direct.ReferenceMode}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State} {identifier : Clight.Ident} {block : Block} {word : Value}
    (absent : targetLocals identifier = none)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (load : memory.load .int64 block 0 = some word)
    (shape : (∃ target offset, word = .pointer target offset) ∨ ∃ bits, word = .long bits) :
    ClightSemantics.EvalExpr (clightModel program runtime) targetLocals targetTemps memory
      (groundReadExpression mode identifier) word := by
  cases mode
  · exact .lvalue (.global absent symbol) (dereference_objectPointer_of_load load)
  · exact .cast (.lvalue (.global absent symbol) (dereference_objectPointer_of_load load))
      (Closure.cast_objectPointer_self shape)
  · exact .lvalue (.global absent symbol) (dereference_objectPointer_of_load load)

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
  exact
    located.afterLetPrefix notTail emission prefixLowering
      (by simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels])
      (located.entry.afterLetPrefix notTail emission prefixLowering id id childInvariant)

/--
The ground read `x = (lean_object *)(g);` or `x = g;` (`groundReadExpression` in the reference mode
`mode`) of a `let x := v` of object type is a same-world assignment with the source value `value`,
when the generated function relation holds, the local `x` has the block `destinationBlock`, `g` is
no local and names the block `block`, `value` is an object value, a tagged scalar or a heap
address (`Value.IsObject`), and `block` holds at offset 0 a word related to `value` in the world
`allocation`: the tagged word of the scalar, or the pointer to offset 0 of the block of the
allocated address.
-/
theorem groundRead {mode : Direct.ReferenceMode}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {sourceState : Runtime.State}
    {identifier : Clight.Ident}
    {block destinationBlock : Block}
    {value : SourceValue}
    {word : Value}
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
    (object : value.IsObject)
    (load : initialMemory.load .int64 block 0 = some word)
    (related : allocation.ValueRelation value word) :
    Nonempty
      (LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination (groundReadExpression mode identifier) value) := by
  have byValue : ClightSemantics.ByValueType destination.generatedLocal.binding.type :=
    generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
  have destinationType := letObjectDestinationType destination objectType
  have shape : (∃ target offset, word = .pointer target offset) ∨ ∃ bits, word = .long bits := by
    rcases related with ⟨representation, -⟩
    cases representation <;> simp_all [CertiLean.Runtime.Value.IsObject]
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar (value := word) byValue destinationLookup
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type word := by
    intro memory
    rw [destinationType]
    exact Closure.cast_objectPointer_self shape
  exact ⟨{
    rightValue := word
    evaluateRight := evalGroundReadExpression absent symbol load shape
    converted := word
    cast := by
      have typeOf : (groundReadExpression mode identifier).typeOf =
          destination.generatedLocal.binding.type := by
        rw [destinationType]
        cases mode <;> rfl
      rw [typeOf]
      exact casted initialMemory
    block := destinationBlock
    destinationLookup := destinationLookup
    finalMemory := finalMemory
    assignment := assignment
    casted := casted
    valueRelated := related
  }⟩

end LetAssignmentExecution

/--
`RootFrame.StaticsPlaced frame context input statics rootAllocation`: at
`some ⟨reserved, rootMemory, _⟩`, the table `statics` is placed in `rootMemory` at `reserved`
blocks in the world `rootAllocation` at the signatures of the direct context `context`
(`StaticValues.PlacedAt`); at `none`, where no root memory is fixed, the table is empty.
-/
def RootFrame.StaticsPlaced (frame : Option RootFrame) (context : Direct.Context)
    (input : Clight.ProgramInput) (statics : StaticValues) (rootAllocation : BlockAllocation) :
    Prop :=
  match frame with
  | none => statics.pointers = []
  | some ⟨reserved, rootMemory, _⟩ =>
      statics.PlacedAt context input reserved rootAllocation rootMemory

/-- A table placed at the root of `frame` stays readable in every world that the root world
extends and every memory that preserves the frame: the identifier of each entry names a block
that holds, at offset 0 and at the chunk of the value of the entry's name
(`OnceStatics.slotChunk`), a value related to it. -/
theorem RootFrame.StaticsPlaced.entry {frame : Option RootFrame} {context : Direct.Context}
    {input : Clight.ProgramInput}
    {statics : StaticValues} {rootAllocation allocation : BlockAllocation}
    {memory : Memory.State} {name : Name} {identifier : Clight.Ident}
    (placed : RootFrame.StaticsPlaced frame context input statics rootAllocation)
    (extension : rootAllocation.Extends allocation)
    (preserved : RootFrame.Preserves frame memory)
    (member : (name, identifier) ∈ statics.pointers) :
    ∃ block word, (Global.ofProgram input).findSymbol identifier = some block ∧
      memory.load (OnceStatics.slotChunk (statics.value name)) block 0 = some word ∧
      allocation.ValueRelation (statics.value name) word := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · change statics.pointers = [] at placed
    rw [placed] at member
    cases member
  · obtain ⟨block, word, symbol, _, _, load, related⟩ :=
      StaticValues.PlacedAt.transport placed extension preserved _ member
    exact ⟨block, word, symbol, load, related⟩

/-- The value of the name of an entry of a table placed at the root of `frame` has the IR type of
the signature of every function that `context` gives the name. -/
theorem RootFrame.StaticsPlaced.typed {frame : Option RootFrame} {context : Direct.Context}
    {input : Clight.ProgramInput} {statics : StaticValues} {rootAllocation : BlockAllocation}
    {name : Name} {identifier : Clight.Ident}
    (placed : RootFrame.StaticsPlaced frame context input statics rootAllocation)
    (member : (name, identifier) ∈ statics.pointers) :
    ∀ info, Direct.requireFunction context name = .ok info →
      GeneratedValueType (statics.value name) info.signature.type := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · change statics.pointers = [] at placed
    rw [placed] at member
    cases member
  · obtain ⟨_, _, _, _, typed, _⟩ := placed _ member
    exact typed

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
`staticReadLet_entryPremise` from one source fact to another: at its premises, with the fact
`invariant` at the `let` and the fact `nextInvariant` at its continuation, when every evaluation of
the value of the `let` from a source state of `invariant`, followed by the write of the destination,
ends in a source state of `nextInvariant` (`letSteps`), a recursive simulation of the continuation
at `nextInvariant` extends to the `let` at `invariant`. `staticReadLet_entryPremise` is its instance
`nextInvariant := invariant`, with `letSteps` from `LetPreservesWith.holds`.
-/
theorem staticReadLetStep_entryPremise
    {nextInvariant : Option (Runtime.State → Prop)}
    {statics : StaticValues}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {identifier : Clight.Ident}
    {surfaceValue : Surface.Expr}
    {rightExpression : Clight.Expr}
    (valueShape : declaration.value = .fap name #[])
    (notCurrent : (directContext.currentFunction == name) = false)
    (lowering :
      ∀ ⦃loweringState : ToClight.State⦄
        (destination : LetLocal directContext LP64ClightContext.context loweringState declaration),
        Direct.emitLet directContext declaration =
            .ok [scalarLiteralSurfaceStatement destination surfaceValue] ∧
          (ToClight.lowerStatement LP64ClightContext.context
              (scalarLiteralSurfaceStatement destination surfaceValue)).run loweringState =
            .ok
              (.sequence .skip
                (.assign (ToClight.localExpr destination.generatedLocal.binding)
                  rightExpression),
                loweringState))
    (valueTyped : GeneratedValueType (statics.value name) declaration.type)
    (execute :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃destinationBlock block : Block⦄ ⦃word : Value⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          targetLocals destination.generatedLocal.binding.identifier =
            some (destinationBlock, destination.generatedLocal.binding.type) →
          targetLocals identifier = none →
          (Global.ofProgram program.input).findSymbol identifier = some block →
          memory.load (OnceStatics.slotChunk (statics.value name)) block 0 = some word →
          allocation.ValueRelation (statics.value name) word →
          Nonempty
            (LetAssignmentExecution program runtime targetLocals targetTemps allocation memory
              destination rightExpression (statics.value name)))
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : RootFrame.StaticsPlaced frame directContext program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (letSteps :
      ∀ ⦃state evaluatedState : Runtime.State⦄ ⦃value : Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    {premise nextPremise : BlockAllocation → Runtime.State → Memory.State → Prop}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃rightExpression : Clight.Expr⦄
        (execution :
          LetAssignmentExecution program runtime targetLocals targetTemps allocation memory
            destination rightExpression (statics.value name)),
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            (sourceState.write declaration.fvarId (statics.value name)) execution.finalMemory →
          premise allocation sourceState memory →
            nextPremise allocation (sourceState.write declaration.fvarId (statics.value name))
              execution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith frame nextInvariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [nextPremise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      [premise] :=
  intro_entryPremise fun {_ targetTemps _ _ sourceState} premises located entryHolds sourceTyped
      holds rootExtension preserved sourceExecution => by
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
    obtain ⟨emission, lowering⟩ := lowering destination
    obtain ⟨block, word, symbol, load, related⟩ := placed.entry rootExtension preserved member
    obtain ⟨execution⟩ :=
      execute (targetTemps := targetTemps) located.entry.invariant.state destinationLookup
        (ClightSemantics.FunctionEntry1LocalAllocation.elim
          located.entry.invariant.localEntry.functionAllocation (·.localAbsent notLocal))
        symbol load related
    have childTyped :
        SourceStateTyped directContext
          (sourceState.write declaration.fvarId (statics.value name)) :=
      sourceTyped.writeEmitted destination.localEmission destination.typeEmission valueTyped
    have childLocated := execution.afterLocated located notTail emission lowering
    obtain ⟨child⟩ :=
      nextRecursive.elim_entryPremise premises childLocated
        (storeKeeps execution childLocated.entry.invariant.state entryHolds)
        childTyped (letSteps holds valueStep) rootExtension
        (preserved.assignLocation premises execution.destinationLookup execution.assignment)
        nextExecution
    exact
      ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
        (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
        (emitBasicBlock_let_singleton notTail emission child.simulation.emission) lowering
        (execution.steps (functionEntry := Clight1FunctionEntry program runtime) lowered.function
          (.sequence (Clight.Statement.sourceSeq (child.simulation.clightStatements ++ clightTail))
            executionContinuation))
        (by simp)⟩

/--
A read `let x := g` (`fap g #[]`, `g` not the current function) of an entry `(g, identifier)` of
the table `statics` extends a recursive simulation `LocatedRecursiveWith` of its continuation
`next` at the entry premise `nextPremise` to the `let` at the entry premise `premise`, at every
root frame, invariant, result relation and Clight tail, when: at every lowering state, the `let` emits as the assignment
of the surface value `surfaceValue` to its local and lowers to `x = e;` with the Clight
expression `rightExpression` (`lowering`); the value of `g` in `statics` has the IR type of the
`let` (`valueTyped`); `e` assigns that value to the local of `x` from every state relation in
which `identifier` is no local and names a block that holds, at offset 0 and at the chunk of the
value, a value related to it (`execute`, a `LetAssignmentExecution`); `identifier` is no parameter
or variable of the lowered function; the table is placed at the root of the frame
(`RootFrame.StaticsPlaced`); every call of `g` in `primitives` leaves the state unchanged and
returns that value (`reads`); the `let` preserves the invariant (`preserves`); and the store of
the read value into the block of `x` takes `premise` to `nextPremise` (`storeKeeps`).
`staticReadLetStep_entryPremise`, its form between two facts, is the common step of
`groundReadLetStep_entryPremise` and `scalarGroundReadLetStep_entryPremise`.
It is `staticReadLetStep_entryPremise` at `nextInvariant := invariant`.
-/
theorem staticReadLet_entryPremise
    {statics : StaticValues}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {identifier : Clight.Ident}
    {surfaceValue : Surface.Expr}
    {rightExpression : Clight.Expr}
    (valueShape : declaration.value = .fap name #[])
    (notCurrent : (directContext.currentFunction == name) = false)
    (lowering :
      ∀ ⦃loweringState : ToClight.State⦄
        (destination : LetLocal directContext LP64ClightContext.context loweringState declaration),
        Direct.emitLet directContext declaration =
            .ok [scalarLiteralSurfaceStatement destination surfaceValue] ∧
          (ToClight.lowerStatement LP64ClightContext.context
              (scalarLiteralSurfaceStatement destination surfaceValue)).run loweringState =
            .ok
              (.sequence .skip
                (.assign (ToClight.localExpr destination.generatedLocal.binding)
                  rightExpression),
                loweringState))
    (valueTyped : GeneratedValueType (statics.value name) declaration.type)
    (execute :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃destinationBlock block : Block⦄ ⦃word : Value⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          targetLocals destination.generatedLocal.binding.identifier =
            some (destinationBlock, destination.generatedLocal.binding.type) →
          targetLocals identifier = none →
          (Global.ofProgram program.input).findSymbol identifier = some block →
          memory.load (OnceStatics.slotChunk (statics.value name)) block 0 = some word →
          allocation.ValueRelation (statics.value name) word →
          Nonempty
            (LetAssignmentExecution program runtime targetLocals targetTemps allocation memory
              destination rightExpression (statics.value name)))
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : RootFrame.StaticsPlaced frame directContext program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (preserves : LetPreservesWith invariant primitives declaration)
    {premise nextPremise : BlockAllocation → Runtime.State → Memory.State → Prop}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃rightExpression : Clight.Expr⦄
        (execution :
          LetAssignmentExecution program runtime targetLocals targetTemps allocation memory
            destination rightExpression (statics.value name)),
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            (sourceState.write declaration.fvarId (statics.value name)) execution.finalMemory →
          premise allocation sourceState memory →
            nextPremise allocation (sourceState.write declaration.fvarId (statics.value name))
              execution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [nextPremise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      [premise] :=
  staticReadLetStep_entryPremise valueShape notCurrent lowering valueTyped execute notLocal member
    placed reads (fun _ _ _ holds step => preserves.holds holds step) storeKeeps nextRecursive

/--
A ground read `let x := g` (`fap g #[]`, object type, `g` not the current function) extends a
recursive simulation `LocatedRecursiveWith` of its continuation `next` at the fact `nextInvariant`
and the entry premise `nextPremise` to the `let` at the fact `invariant` and the entry premise
`premise`, at every root frame, result relation and Clight tail, when: the emitter's entry `info`
of `g` is an ordinary declaration without parameters whose reference mode is not `closedTerm` (a
simple ground declaration or an ordinary one), whose signature is at an object type and whose C
name resolves to the Clight identifier `identifier`; `identifier` is no parameter or variable of
the lowered function; `(g, identifier)` is an entry of the table `statics`, placed at the root of
the frame at the signatures of the context (`RootFrame.StaticsPlaced`), so the value of `g` in
`statics` is a tagged scalar or a heap address; every call of `g` in `primitives` leaves the state
unchanged and returns that value (`reads`, as under `Primitives.withWarmCells` at
`StaticValues.stored`); every evaluation of the value of the `let` from a source state of
`invariant`, followed by the write of the destination, ends in a source state of `nextInvariant`
(`letSteps`); and the store of the read word into the block of `x` takes `premise` to
`nextPremise` (`storeKeeps`: from the world, source state and memory before the assignment of a
`LetAssignmentExecution` to its final memory and the source state with the value written, given
the state relation there). The step is the assignment `x = (lean_object *)(g);`, or `x = g;` in
the ordinary mode, of the word that the block of `identifier` holds, the tagged word or the
pointer; it writes only the block of `x`, which is not reserved.
-/
theorem groundReadLetStep_entryPremise
    {nextInvariant : Option (Runtime.State → Prop)}
    {statics : StaticValues}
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
    (referenceMode : info.referenceMode ≠ .closedTerm)
    (parameters : info.signature.params = #[])
    (signatureObject : Direct.isObjectType info.signature.type = true)
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : RootFrame.StaticsPlaced frame directContext program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (letSteps :
      ∀ ⦃state evaluatedState : Runtime.State⦄ ⦃value : Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    {premise nextPremise : BlockAllocation → Runtime.State → Memory.State → Prop}
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        ⦃rightExpression : Clight.Expr⦄
        (execution :
          LetAssignmentExecution program runtime targetLocals targetTemps allocation memory
            destination rightExpression (statics.value name)),
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            (sourceState.write declaration.fvarId (statics.value name)) execution.finalMemory →
          premise allocation sourceState memory →
            nextPremise allocation (sourceState.write declaration.fvarId (statics.value name))
              execution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith frame nextInvariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [nextPremise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      [premise] :=
  have object :=
    (placed.typed member info infoRequired).isObject_of_isObjectType signatureObject
  have valueTyped : GeneratedValueType (statics.value name) declaration.type :=
    match statics.value name, object with
    | .tagged payload, _ =>
        .tagged payload _ (Direct.ofImpureType_of_isObjectType declaration.type objectType)
    | .heap address, _ =>
        .heap address _ (Direct.ofImpureType_of_isObjectType declaration.type objectType)
    | .scalar _, object => object.elim
  staticReadLetStep_entryPremise valueShape notCurrent
    (fun _ destination =>
      groundReadLowering destination valueShape objectType infoRequired callMode referenceMode
        parameters identifierResolution)
    valueTyped
    (fun _ _ _ _ targetTemps destination _ _ _ relation destinationLookup absent symbol load
        related =>
      LetAssignmentExecution.groundRead (mode := info.referenceMode) (targetTemps := targetTemps)
        relation destination objectType destinationLookup absent symbol object
        (OnceStatics.slotChunk_of_isObject object ▸ load) related)
    notLocal member placed reads letSteps storeKeeps nextRecursive

/--
A ground read `let x := g` (`fap g #[]`, object type, `g` not the current function) extends a
recursive simulation `LocatedRecursiveWith` of its continuation `next` at every root frame,
invariant, result relation and Clight tail to the `let`, under the premises of
`groundReadLetStep_entryPremise` at the one fact `invariant`, without `storeKeeps` and with the
`let` preserving `invariant` (`preserves`) in place of `letSteps`: it is
`groundReadLetStep_entryPremise` at the entry premise `fun _ _ _ => True` and `letSteps` from
`LetPreservesWith.holds`, added to `nextRecursive` (`append_entryPremises`) and dropped
(`drop_entryPremise`).
-/
theorem groundReadLet
    {statics : StaticValues}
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
    (referenceMode : info.referenceMode ≠ .closedTerm)
    (parameters : info.signature.params = #[])
    (signatureObject : Direct.isObjectType info.signature.type = true)
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : RootFrame.StaticsPlaced frame directContext program.input statics rootAllocation)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  drop_entryPremise (fun _ _ _ _ _ => trivial)
    (groundReadLetStep_entryPremise (premise := fun _ _ _ => True) valueShape objectType
      notCurrent infoRequired callMode referenceMode parameters signatureObject identifierResolution
      notLocal member placed reads (fun _ _ _ holds step => preserves.holds holds step)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
      (nextRecursive.append_entryPremises [fun _ _ _ => True]))

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
