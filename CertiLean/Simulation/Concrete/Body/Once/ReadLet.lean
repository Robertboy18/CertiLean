/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.GroundRead
public import CertiLean.Simulation.Concrete.Body.Once.Read
public import CertiLean.Simulation.Concrete.Main.Inline

/-!
# The once read `x = once(&c, &c_once, _init_c);`

A `let x := c` whose value is the full application, without arguments, of an extracted closed term
`c` (`fap c #[]`, closed-term reference mode) is emitted as the call `once(&c, &c_once, _init_c)`
of the `lean.h` once read `once` of the IR type of `x` (`EmitC.Direct.closedTermReadName`:
`lean_obj_once`, lines 3821-3826 of the 4.37.0 header, for the object types, and `lean_uint8_once`
to `lean_usize_once`, `lean_float32_once`, `lean_float_once`, lines 3830-3889, for the scalar
types). This module inverts that emission and lowering at every IR type, runs the call on its warm
path and proves the step lemma of the once read at `LocatedRecursiveWith` for a filled once cell,
for every source value of the IR type.

* `clight1TypedOnceWarm_callReturn`: in the concrete model with the Clight1 entry, a call of the
  Clight1 once read at a slot type `valueType` read by value at a chunk
  (`OnceHeaderClight.clight1TypedFunction`, the body that a unit with a once cell defines) on a
  slot and a cell whose `state` loads 1 returns the content of the slot to every caller frame, in
  a memory that preserves every block of the memory of the call
  (`OnceExecution.Clight1TypedWarmExecution.steps`); `clight1OnceWarm_callReturn` is its instance
  at `lean_object *` (`OnceHeaderClight.clight1Function`).
* `typedOnceReadArguments`, `typedOnceReadCall`, `typedOnceReadSurfaceValue`: the Clight arguments
  `&c`, `&c_once`, `_init_c`, the call `t = once(&c, &c_once, _init_c);` into a fresh temporary
  `t` and the Surface C value of the read, through the prototype of the once read
  (`Direct.onceParameterTypes`).
* `typedOnceReadLowering`: in the closed-term reference mode, `Direct.emitLet` gives the single
  assignment `x = once(&c, &c_once, _init_c);` at every IR type whose closed-term read is `once`,
  which lowers at the LP64 context to the call into the fresh temporary of the lowering state
  followed by `x = t;`.
* `typedOnceResolution`, `typedOnceReadArguments_evaluation`, `typedOnceReadStatement_warm`: the
  global once read of a program that defines it resolves to its body, the arguments evaluate to the
  pointers to the blocks of their global symbols, and the lowered statement runs warm to `skip`,
  with the content of the slot in `t` and assigned through `x`.
* `GeneratedValueType.accessMode_slotChunk`: the slot type of every IR type is read by value at the
  chunk `OnceStatics.slotChunk` of every source value of that type.
* `RootFrame.OnceFilled`, `RootFrame.OnceFilled.of_warm`: the once cell is filled with a source
  value at the root of the frame; this holds at a root frame whose root memory makes the table of
  once cells warm (`OnceStatics.Warm`), for the stored value of the name.
* `Runtime.Primitives.withWarmCells_call_eq`: every call of a name with a stored value at the
  primitives with warm cells (`Runtime.Primitives.withWarmCells`) leaves the state unchanged and
  returns that value.
* `LocatedRecursiveWith.onceReadLet`: the step lemma of the once read at `LocatedRecursiveWith`,
  for every once read, every IR type and every source value of that type, for a once cell filled
  at the root of the frame (`RootFrame.OnceFilled`, under which the read takes the warm path): the
  `LetCallOutcome` of the call and its assignment advances the located entry of the `let`
  (`LocatedEntryRelation.afterLetCall`).

The cold path (the call of the cold function) and the filling of the cells are not in this module.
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
open CertiLean.EmitC.Simulation

/--
The warm path of the Clight1 once function whose slot has the type `valueType`
(`OnceHeaderClight.clight1TypedFunction`) in the concrete model of a checked program with the
Clight1 entry, for a slot type read by value at `chunk`, pairwise distinct parameter identifiers
and a cell layout with `state` at offset zero: from a memory where the valid block of the cell
loads the 32-bit integer 1 as its `state` and the valid block of the slot loads `target` at
`chunk`, kept by the cast from `valueType` to `valueType`, the call from every caller frame runs
back to the caller, which executes `skip` with `target` in the result temporary, in a memory that
preserves every block of the memory of the call. The cold path is not called.
-/
theorem clight1TypedOnceWarm_callReturn {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {valueType : Clight.CType} {chunk : Clight.MemoryChunk}
    {memory : Memory.State}
    {slotBlock cellBlock : Block} {slotOffset cellOffset : Offset} {initValue target : Value}
    (access : accessMode valueType = .byValue chunk)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotValid : memory.validBlock slotBlock)
    (cellValid : memory.validBlock cellBlock)
    (cellState : memory.load .int32 cellBlock (Int.ofNat cellOffset.toNat) = some (.int 1))
    (slotContent : memory.load chunk slotBlock (Int.ofNat slotOffset.toNat) = some target)
    (cast :
      ∀ later : Memory.State,
        Scalar.cast (Memory.scalarContext program.composites) target valueType valueType later =
          some target) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))
            [.pointer slotBlock slotOffset, .pointer cellBlock cellOffset, initValue]
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          [(clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace]
          (.executing caller .skip continuation callerLocals (callerTemps.set result target)
            finalMemory) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at separated
  obtain ⟨⟨slotCell, slotInit⟩, cellInit⟩ := separated
  obtain ⟨locals, temps, bodyMemory, entry⟩ :=
    functionEntry_nonempty program runtime (OnceHeaderClight.clight1TypedFunction ids valueType)
      [.pointer slotBlock slotOffset, .pointer cellBlock cellOffset, initValue] memory
      (by simp [OnceHeaderClight.clight1TypedFunction, slotCell, slotInit, cellInit])
      (by
        intro parameter member
        simp only [OnceHeaderClight.clight1TypedFunction, List.mem_cons, List.not_mem_nil,
          or_false] at member
        rcases member with rfl | rfl | rfl <;> exact .pointer _ _)
      rfl
  have entryPreservation := Memory.functionEntry_preservesExistingBlocks program runtime entry
  obtain ⟨finalMemory, freeLocals, preservation⟩ :=
    Memory.functionEntry_freeLocals program runtime entry
  obtain ⟨slotRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .head _ _)
    ((pointerMemory program runtime).pointerAssignmentReadback _ _ slotBlock slotOffset)
  obtain ⟨cellRead⟩ := GeneratedMain.Clight1Execution.Parameters.selected_nonempty entry
    (by exact .tail _ _ _ (.head _ _))
    ((pointerMemory program runtime).pointerAssignmentReadback _ _ cellBlock cellOffset)
  let execution :
      OnceExecution.Clight1TypedWarmExecution (clightModel program runtime)
        (Clight1FunctionEntry program runtime) ids valueType (.pointer slotBlock slotOffset)
        (.pointer cellBlock cellOffset) initValue (.int 1) (Scalar.valueOfBool true) target target
        memory bodyMemory finalMemory :=
    { locals := locals
      temps := temps
      entry := entry
      slotParameter := slotRead
      cellParameter := cellRead
      slotBlock := slotBlock
      slotOffset := slotOffset
      slotValue_eq := rfl
      slotLoad := by
        change Memory.dereferenceLocation valueType bodyMemory slotBlock slotOffset .full =
          some target
        rw [← entryPreservation.dereferenceLocation slotValid]
        simp only [Memory.dereferenceLocation, access]
        rw [Memory.State.loadPointer_eq]
        exact slotContent
      cellBlock := cellBlock
      cellOffset := cellOffset
      cellValue_eq := rfl
      cellByReference := rfl
      stateDelta := Offset.zero
      stateBitfield := .full
      stateOffset := stateOffset
      stateLoad := by
        change Memory.dereferenceLocation _ bodyMemory cellBlock (Offset.add cellOffset Offset.zero)
          .full = some (.int 1)
        rw [← entryPreservation.dereferenceLocation cellValid]
        show memory.loadPointer .int32 cellBlock (Offset.add cellOffset Offset.zero) = _
        rw [Memory.State.loadPointer_eq, Offset.add_zero]
        exact cellState
      comparison := rfl
      warm := rfl
      returnCast := cast bodyMemory
      freeLocals := freeLocals }
  exact ⟨finalMemory, preservation, fun caller result callerLocals callerTemps continuation =>
    execution.steps caller result callerLocals callerTemps continuation⟩

/-- The Clight arguments `&c`, `&c_once` and `_init_c` of the once read whose slot has the type
`valueType`, for the Clight identifiers `slot`, `cell` and `init` of the slot, the once cell and
the initializer. -/
def typedOnceReadArguments (ids : OnceHeaderClight.Identifiers) (valueType : Clight.CType)
    (slot cell init : Clight.Ident) : List Clight.Expr :=
  [.addressOf (.variable slot valueType) (ToClight.pointerType valueType),
    .addressOf (.variable cell (OnceCellClight.type ids.cell))
      (OnceHeaderClight.cellPointerType ids),
    .variable init (OnceHeaderClight.typedInitFunctionType valueType)]

/-- The Clight call `temporary = once(&c, &c_once, _init_c);` of the once read `ids.once` whose
slot has the type `valueType`. -/
def typedOnceReadCall (ids : OnceHeaderClight.Identifiers) (valueType : Clight.CType)
    (slot cell init temporary : Clight.Ident) : Clight.Statement :=
  .call (some temporary) (.variable ids.once (OnceHeaderClight.typedOnceFunctionType ids valueType))
    (typedOnceReadArguments ids valueType slot cell init)

/-- The Surface C value `once(&c, &c_once, _init_c)` emitted for the read through the once
function `onceName` of the extracted closed term of Surface C type `surface` whose C name is
`cName` and whose initializer is `initName`. -/
def typedOnceReadSurfaceValue (onceName : String) (surface : Surface.CType)
    (cName initName : String) : Surface.Expr :=
  Direct.runtimeCallWithPrototype onceName surface (Direct.onceParameterTypes surface)
    [.addressOf (.global cName surface) (.pointer surface),
      .addressOf (.global (cName ++ "_once") (.named "lean_once_cell_t"))
        (.pointer (.named "lean_once_cell_t")),
      .global initName (.function surface [])]

/--
The emission of `let x := c` (`fap c #[]`), where `c` is a function of the direct context with no
parameters, the ordinary call mode and the closed-term reference mode, at a type that emits as the
non-`void` Surface C type `surface` and whose closed-term read is `onceName`, is the single
assignment `x = once(&c, &c_once, _init_c);`. At the LP64 context, where `surface` lowers to
`valueType`, `onceName` resolves to `ids.once`, the cell identifiers of `ids` are those of the
context, and the C names of `c`, `c_once` and `_init_c` resolve to `slot`, `cell` and `init`, that
assignment lowers to the call `t = once(&c, &c_once, _init_c);` into the fresh temporary `t` of
the lowering state, followed by `x = t;` on the generated local of `x`; the final state is that of
the temporary.
-/
theorem typedOnceReadLowering
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    (valueShape : declaration.value = .fap name #[])
    (surfaceType : Direct.ofImpureType declaration.type = .ok surface)
    (nonvoid : surface ≠ .void)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (valueTypeLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (fresh : ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState valueType) :
    Direct.emitLet directContext declaration =
        .ok [scalarLiteralSurfaceStatement destination
          (typedOnceReadSurfaceValue onceName surface info.cName info.initName)] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarLiteralSurfaceStatement destination
            (typedOnceReadSurfaceValue onceName surface info.cName info.initName))).run
          loweringState =
        .ok
          (.sequence
            (.sequence .skip (typedOnceReadCall ids valueType slot cell init fresh.identifier))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier valueType)),
            fresh.finalState) := by
  have destinationSurfaceType : destination.destinationSurfaceType = surface :=
    Except.ok.inj (destination.typeEmission.symm.trans surfaceType)
  have reference :
      Direct.leanFunctionReference info declaration.type =
        .ok (typedOnceReadSurfaceValue onceName surface info.cName info.initName) := by
    unfold Direct.leanFunctionReference
    rw [surfaceType]
    simp only [referenceMode, readName]
    rfl
  have full :
      Direct.emitFullApplication directContext declaration name #[] =
        .ok [scalarLiteralSurfaceStatement destination
          (typedOnceReadSurfaceValue onceName surface info.cName info.initName)] := by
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
  · have cellType : LP64ClightContext.context.namedType "lean_once_cell_t" =
        some (OnceCellClight.type ids.cell) := by
      rw [cellIdentifiers]; rfl
    have leftLowering :=
      SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
        destination.generatedLocal.binding (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType destination.generatedLocal.resolves
        destination.generatedLocal.kind
    have assignmentLowering :=
      ToClight.lower_assignment_call_no_setup
        (context := LP64ClightContext.context)
        (initialState := loweringState)
        (leftState := loweringState)
        (functionState := loweringState)
        (argumentState := loweringState)
        (finalState := fresh.finalState)
        (surfaceLeft :=
          .local (Direct.binderName declaration.binderName) destination.destinationSurfaceType)
        (surfaceFunction :=
          Direct.runtimeFunctionWithPrototype onceName surface (Direct.onceParameterTypes surface))
        (surfaceArguments :=
          [.addressOf (.global info.cName surface) (.pointer surface),
            .addressOf (.global (info.cName ++ "_once") (.named "lean_once_cell_t"))
              (.pointer (.named "lean_once_cell_t")),
            .global info.initName (.function surface [])])
        (surfaceResult := surface)
        (clightLeft := .variable (ToClight.localExpr destination.generatedLocal.binding))
        (clightFunction :=
          .variable ids.once (OnceHeaderClight.typedOnceFunctionType ids valueType))
        (clightArguments := typedOnceReadArguments ids valueType slot cell init)
        (clightResult := valueType)
        (result := fresh.identifier)
        nonvoid
        leftLowering
        (by
          simp [Direct.runtimeFunctionWithPrototype, Direct.onceParameterTypes, ToClight.lowerExpr,
            ToClight.resolveIdentifier, ToClight.ofTypes, ToClight.decayArray,
            onceResolution, cellType, valueTypeLowering, ToClight.ofType,
            ToClight.pointerType,
            OnceHeaderClight.typedOnceFunctionType,
            OnceHeaderClight.typedParameterTypes,
            OnceHeaderClight.cellPointerType, OnceHeaderClight.typedInitPointerType,
            OnceHeaderClight.typedInitFunctionType,
            Bind.bind, Pure.pure, Except.bind, Except.pure, StateT.bind, StateT.lift, StateT.pure,
            StateT.run, liftM, MonadLiftT.monadLift, MonadLift.monadLift] <;> rfl)
        (by
          simp [typedOnceReadArguments, ToClight.lowerExprList, ToClight.lowerExpr,
            ToClight.lowerLValue,
            ToClight.resolveIdentifier, ToClight.ofTypes, ToClight.decayArray,
            cellType, slotResolution, cellResolution, initResolution, valueTypeLowering,
            ToClight.ofType,
            ToClight.pointerType, OnceHeaderClight.cellPointerType,
            OnceHeaderClight.typedInitFunctionType,
            Bind.bind, Pure.pure, Except.bind, Except.pure, StateT.bind, StateT.lift, StateT.pure,
            StateT.run, liftM, MonadLiftT.monadLift, MonadLift.monadLift]
          first | rfl | exact ⟨rfl, rfl⟩)
        valueTypeLowering
        fresh.lower
    simpa [scalarLiteralSurfaceStatement, typedOnceReadSurfaceValue, typedOnceReadCall,
      Direct.runtimeCallWithPrototype, ToClight.assignLValue] using assignmentLowering

/-- The global `ids.once` of a checked program whose definitions, with pairwise distinct names,
define it as the Clight1 body `OnceHeaderClight.clight1TypedFunction ids valueType`, resolves to
that body from every local environment without a local of that name. -/
def typedOnceResolution {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {valueType : Clight.CType}
    (memory : Memory.State)
    (locals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (member :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (onceAbsent : locals ids.once = none) :
    InternalFunctionExecution.Resolution (clightModel program runtime) locals memory ids.once
      (OnceHeaderClight.typedOnceFunctionType ids valueType)
      (OnceHeaderClight.clight1TypedFunction ids valueType) :=
  let resolution :=
    (Laws.globalEnvironment program runtime memory).resolveFunctionMember namesNodup member
      locals onceAbsent
  { block := resolution.block
    value := resolution.value
    localAbsent := resolution.localAbsent
    symbol := resolution.symbol
    dereference := resolution.dereference
    findFunction := resolution.findFunction }

/-- In a caller with no locals named `c`, `c_once` or `_init_c`, whose global symbols are the
blocks `slotBlock`, `cellBlock` and `initBlock`, the arguments `&c`, `&c_once` and `_init_c` of the
once read whose slot has the type `valueType` evaluate at its parameter types to the pointers to
offset zero of those blocks. -/
theorem typedOnceReadArguments_evaluation {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {valueType : Clight.CType}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State} {slot cell init : Clight.Ident} {slotBlock cellBlock initBlock : Block}
    (slotAbsent : locals slot = none) (cellAbsent : locals cell = none)
    (initAbsent : locals init = none)
    (slotSymbol : (clightModel program runtime).findSymbol slot = some slotBlock)
    (cellSymbol : (clightModel program runtime).findSymbol cell = some cellBlock)
    (initSymbol : (clightModel program runtime).findSymbol init = some initBlock) :
    ClightSemantics.EvalExprList (clightModel program runtime) locals temps memory
      (typedOnceReadArguments ids valueType slot cell init)
      (OnceHeaderClight.typedParameterTypes ids valueType)
      [.pointer slotBlock Offset.zero, .pointer cellBlock Offset.zero,
        .pointer initBlock Offset.zero] :=
  .cons (.addressOf (.global slotAbsent slotSymbol)) rfl
    (.cons (.addressOf (.global cellAbsent cellSymbol)) rfl
      (.cons (.lvalue (.global initAbsent initSymbol) rfl) rfl .nil))

/--
The warm once read whose slot has the type `valueType`, in the concrete model with the Clight1
entry. From a memory as in `clight1TypedOnceWarm_callReturn`, with `ids.once` resolved to its
Clight1 body `OnceHeaderClight.clight1TypedFunction ids valueType` and the arguments evaluated to
the slot, the cell and `initValue`, there is a memory `finalMemory` that preserves every block of
the memory of the call such that, for every l-value `left` evaluated in `finalMemory` and every
assignment there of the cast of `target`, the statement
`{ ; t = once(&c, &c_once, _init_c); } left = t;` runs to `skip` with `target` in `t`.
-/
theorem typedOnceReadStatement_warm {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {valueType : Clight.CType} {chunk : Clight.MemoryChunk}
    {memory : Memory.State}
    {slotBlock cellBlock : Block} {slotOffset cellOffset : Offset} {initValue target : Value}
    (access : accessMode valueType = .byValue chunk)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotValid : memory.validBlock slotBlock)
    (cellValid : memory.validBlock cellBlock)
    (cellState : memory.load .int32 cellBlock (Int.ofNat cellOffset.toNat) = some (.int 1))
    (slotContent : memory.load chunk slotBlock (Int.ofNat slotOffset.toNat) = some target)
    (cast :
      ∀ later : Memory.State,
        Scalar.cast (Memory.scalarContext program.composites) target valueType valueType later =
          some target)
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
        (OnceHeaderClight.typedParameterTypes ids valueType)
        [.pointer slotBlock slotOffset, .pointer cellBlock cellOffset, initValue]) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (left : Clight.Expr)
        (continuation : ClightSemantics.Continuation (clightModel program runtime))
        {block : (clightModel program runtime).Block}
        {offset : (clightModel program runtime).Offset}
        {bitfield : (clightModel program runtime).Bitfield}
        {converted : Value} {assigned : Memory.State},
        ClightSemantics.EvalLValue (clightModel program runtime) locals
            (temps.set temporary target) finalMemory left block offset bitfield →
          (clightModel program runtime).cast target valueType left.typeOf finalMemory =
            some converted →
          (clightModel program runtime).assign left.typeOf finalMemory block offset bitfield
            converted assigned →
          ∃ traces,
            ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.executing caller
                (.sequence
                  (.sequence .skip (typedOnceReadCall ids valueType slot cell init temporary))
                  (.assign left (.tempVariable temporary valueType)))
                continuation locals temps memory)
              traces
              (.executing caller .skip continuation locals (temps.set temporary target)
                assigned) := by
  obtain ⟨finalMemory, preservation, callee⟩ :=
    clight1TypedOnceWarm_callReturn access separated stateOffset slotValid cellValid cellState
      slotContent cast
  refine ⟨finalMemory, preservation, ?_⟩
  intro left continuation block offset bitfield converted assigned lvalue castResult assignment
  exact ⟨_, ClightSemantics.Steps.sequence_skip_resolved_call_result_assign
    (calledFunction := .internal (OnceHeaderClight.clight1TypedFunction ids valueType))
    ⟨resolution.value, rfl, resolution.evaluation temps, arguments,
      resolution.findFunction, rfl⟩
    (callee caller temporary locals temps _) lvalue castResult assignment⟩

/--
The warm path of the Clight1 `lean_obj_once(loc, tok, init)` (`OnceHeaderClight.clight1Function`)
in the concrete model of a checked program with the Clight1 entry, for pairwise distinct parameter
identifiers and a cell layout with `state` at offset zero: from a memory where the valid block of
the cell loads the 32-bit integer 1 as its `state` and the valid block of the slot loads the 64-bit
word `target`, kept by the `lean_object *` to `lean_object *` cast, the call from every caller frame
runs back to the caller, which executes `skip` with `target` in the result temporary, in a memory
that preserves every block of the memory of the call. `lean_obj_once_cold` is not called.
-/
theorem clight1OnceWarm_callReturn {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {memory : Memory.State}
    {slotBlock cellBlock : Block} {slotOffset cellOffset : Offset} {initValue target : Value}
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (slotValid : memory.validBlock slotBlock)
    (cellValid : memory.validBlock cellBlock)
    (cellState : memory.load .int32 cellBlock (Int.ofNat cellOffset.toNat) = some (.int 1))
    (slotContent : memory.load .int64 slotBlock (Int.ofNat slotOffset.toNat) = some target)
    (cast :
      ∀ later : Memory.State,
        Scalar.cast (Memory.scalarContext program.composites) target
            (OnceHeaderClight.objectPointerType ids) (OnceHeaderClight.objectPointerType ids)
            later =
          some target) :
    ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
      ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (continuation : ClightSemantics.Continuation (clightModel program runtime)),
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal (OnceHeaderClight.clight1Function ids))
            [.pointer slotBlock slotOffset, .pointer cellBlock cellOffset, initValue]
            (.call (some result) caller callerLocals callerTemps continuation) memory)
          [(clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace, (clightModel program runtime).emptyTrace,
            (clightModel program runtime).emptyTrace]
          (.executing caller .skip continuation callerLocals (callerTemps.set result target)
            finalMemory) :=
  clight1TypedOnceWarm_callReturn (valueType := OnceHeaderClight.objectPointerType ids) rfl
    separated stateOffset slotValid cellValid cellState slotContent cast

/-- The slot of a once cell that holds `value`, of the IR type `type` that emits as `surface` and
lowers at the LP64 context to `valueType`, is read by value at the chunk `OnceStatics.slotChunk`
of `value`. -/
theorem GeneratedValueType.accessMode_slotChunk {value : SourceValue} {type : Expr}
    {surface : Surface.CType} {valueType : Clight.CType}
    (typed : GeneratedValueType value type)
    (surfaceEmission : Direct.ofImpureType type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType) :
    accessMode valueType = .byValue (OnceStatics.slotChunk value) := by
  cases typed with
  | tagged _ _ emission | heap _ _ emission =>
      cases Except.ok.inj (surfaceEmission.symm.trans emission)
      cases Except.ok.inj (slotLowering.symm.trans
        (RuntimeHeaderClight.ofType_leanObjectPointer LP64ClightContext.context))
      rfl
  | scalar scalar =>
      cases scalar <;> cases Except.ok.inj (surfaceEmission.symm.trans rfl) <;>
        simp [ToClight.ofType, ToClight.sizeType, ToClight.intType,
          LP64ClightContext.context, Surface.TargetModel.lp64, Pure.pure,
          Except.pure] at slotLowering <;>
        subst slotLowering <;> rfl

/--
`RootFrame.OnceFilled frame input rootAllocation value slot cell init`: the once cell of a closed
term is filled with the source value `value` at the root of `frame`. In every world `allocation`
that `rootAllocation` extends and every memory that preserves `frame`, the global symbols `slot`,
`cell` and `init` (of `c`, `c_once` and `_init_c`) of `input` name blocks, the blocks of `slot`
and `cell` are valid, the block of `slot` holds at offset 0, at the chunk of `value`
(`OnceStatics.slotChunk`), a value related to `value` in `allocation`, and the 32-bit `state` at
offset 0 of the block of `cell` is 1.
-/
def RootFrame.OnceFilled (frame : Option RootFrame) (input : Clight.ProgramInput)
    (rootAllocation : BlockAllocation) (value : SourceValue)
    (slot cell init : Clight.Ident) : Prop :=
  ∀ {allocation : BlockAllocation} {memory : Memory.State},
    rootAllocation.Extends allocation → RootFrame.Preserves frame memory →
    ∃ (slotBlock cellBlock initBlock : Block) (target : Value),
      (Global.ofProgram input).findSymbol slot = some slotBlock ∧
      (Global.ofProgram input).findSymbol cell = some cellBlock ∧
      (Global.ofProgram input).findSymbol init = some initBlock ∧
      memory.validBlock slotBlock ∧ memory.validBlock cellBlock ∧
      memory.load (OnceStatics.slotChunk value) slotBlock 0 = some target ∧
      memory.load .int32 cellBlock 0 = some (.int 1) ∧
      allocation.ValueRelation value target

/-- `RootFrame.OnceFilled` holds at a root frame whose root memory makes the table `statics` warm
(`OnceStatics.Warm`) in its `reserved` blocks, all valid in `rootMemory`, for an entry
`(name, slot, cell)`, with the stored value of `name`, when the global symbol `init` of `input`
names a block. -/
theorem RootFrame.OnceFilled.of_warm {input : Clight.ProgramInput} {statics : OnceStatics}
    {reserved : Block → Prop} {rootMemory : Memory.State} {returnType : Expr}
    {rootAllocation : BlockAllocation} {name : Name}
    {slot cell init : Clight.Ident} {initBlock : Block}
    (warm : statics.Warm input reserved rootAllocation rootMemory)
    (member : (name, slot, cell) ∈ statics.cells)
    (reservedValid : ∀ block, reserved block → rootMemory.validBlock block)
    (initSymbol : (Global.ofProgram input).findSymbol init = some initBlock) :
    RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) input rootAllocation
      (statics.value name) slot cell init := by
  obtain ⟨slotBlock, cellBlock, target, slotSymbol, slotReserved, cellSymbol, cellReserved,
    state, load, relation⟩ := warm _ member
  intro allocation memory extension preserved
  change rootMemory.PreservesReservedBlocks reserved memory at preserved
  exact ⟨slotBlock, cellBlock, initBlock, target, slotSymbol, cellSymbol, initSymbol,
    preserved.validBlock (reservedValid _ slotReserved),
    preserved.validBlock (reservedValid _ cellReserved),
    by rw [← (preserved.agrees slotBlock slotReserved).load _ 0, load],
    by rw [← (preserved.agrees cellBlock cellReserved).load .int32 0, state],
    BlockAllocation.ValueRelation.transport extension relation⟩

/-- The premise `reads` of `LocatedRecursiveWith.onceReadLet` holds at the primitives with warm
cells (`Runtime.Primitives.withWarmCells`) for a name with a stored value: every call of the name
leaves the state unchanged and returns that value. -/
theorem _root_.CertiLean.Runtime.Primitives.withWarmCells_call_eq
    {primitives : Runtime.Primitives} {cells : Name → Option Runtime.Value} {name : Name}
    {value : Runtime.Value} (stored : cells name = some value)
    {arguments : List Runtime.Value} {state state' : Runtime.State} {result : Runtime.Value}
    (call : (primitives.withWarmCells cells).call name arguments state state' result) :
    state' = state ∧ result = value := by
  rw [Runtime.Primitives.withWarmCells_call_stored stored] at call
  cases call with
  | read stored' _ =>
      rw [stored] at stored'
      cases stored'
      exact ⟨rfl, rfl⟩

/--
The emission of `let x := g` (`fap g #[]`), where `g` is an ordinary declaration of the direct
context with no parameters in the ordinary call and reference modes, at an IR type that emits as
`surface`, is the single assignment `x = g;` of the global of `g` at `surface`
(`Direct.leanFunctionReference`), and at the LP64 context, where the C name of `g` resolves to
`identifier` and `surface` lowers to `valueType`, a type read by value (`access`), that assignment
lowers without setup and without changing the lowering state to `x = g;` on the generated local of
`x`, with the variable `g` of type `valueType`.
-/
theorem scalarGroundReadLowering
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration)
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {chunk : Clight.MemoryChunk}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (access : accessMode valueType = .byValue chunk)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .ordinary)
    (parameters : info.signature.params = #[])
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier) :
    Direct.emitLet directContext declaration =
        .ok [scalarLiteralSurfaceStatement destination (.global info.cName surface)] ∧
      (ToClight.lowerStatement LP64ClightContext.context
          (scalarLiteralSurfaceStatement destination (.global info.cName surface))).run
          loweringState =
        .ok
          (.sequence .skip
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.variable identifier valueType)),
            loweringState) := by
  have destinationSurfaceType : destination.destinationSurfaceType = surface :=
    Except.ok.inj (destination.typeEmission.symm.trans surfaceEmission)
  have reference :
      Direct.leanFunctionReference info declaration.type = .ok (.global info.cName surface) := by
    unfold Direct.leanFunctionReference
    rw [surfaceEmission]
    simp only [referenceMode, parameters]
    rfl
  have full :
      Direct.emitFullApplication directContext declaration name #[] =
        .ok [scalarLiteralSurfaceStatement destination (.global info.cName surface)] := by
    simp only [Direct.emitFullApplication, EmitC.Utf8.Expr.bytesIsVoid_eq,
        infoRequired, Direct.emitArgs, parameters, callMode,
      reference, Direct.assignment, surfaceEmission, scalarLiteralSurfaceStatement,
      destinationSurfaceType, Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  refine ⟨?_, ?_⟩
  · unfold Direct.emitLet
    rw [surfaceEmission]
    simp only [valueShape]
    exact full
  · have leftLowering :=
      SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
        destination.generatedLocal.binding (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType destination.generatedLocal.resolves
        destination.generatedLocal.kind
    have decay :
        ToClight.decayArray (.variable identifier valueType) = .variable identifier valueType := by
      unfold ToClight.decayArray
      cases valueType <;> first | rfl | simp [accessMode] at access
    have rightLowering :
        (ToClight.lowerExpr LP64ClightContext.context (.global info.cName surface)).run
            loweringState =
          .ok ({ setup := [], value := .variable identifier valueType }, loweringState) := by
      simp [ToClight.lowerExpr, ToClight.resolveIdentifier, identifierResolution, slotLowering,
        decay, Bind.bind, Pure.pure, Except.bind, Except.pure, StateT.bind, StateT.lift,
        StateT.pure, StateT.run, liftM, MonadLiftT.monadLift, MonadLift.monadLift]
    simpa [scalarLiteralSurfaceStatement, ToClight.assignLValue] using
      ToClight.lower_assignment_no_setup LP64ClightContext.context loweringState loweringState
        loweringState _ _ _ _ leftLowering rightLowering

/-- In the concrete Clight model, a variable of a type read by value at the chunk `chunk`
dereferences, at offset 0 of `block`, to the value that `memory` holds there at `chunk`. -/
theorem dereference_of_load {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {block : Block} {valueType : Clight.CType}
    {chunk : Clight.MemoryChunk} {value : Value}
    (access : accessMode valueType = .byValue chunk)
    (load : memory.load chunk block 0 = some value) :
    (clightModel program runtime).dereference valueType memory block
      (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
      value := by
  show Memory.dereferenceLocation _ memory block Offset.zero .full = some value
  simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq, access]
  exact load

/--
The scalar ground read `x = g;` of a `let x := v` at the IR type of the source value `value`
(`GeneratedValueType`), which emits as `surface` and lowers to `valueType`, is a same-world
assignment with the source value `value`, when the generated function relation holds, the local
`x` has the block `destinationBlock`, `g` is no local and names the block `block`, and `block`
holds at offset 0, at the chunk of `value` (`OnceStatics.slotChunk`), a value related to `value`
in the world `allocation`, in the canonical representation of `valueType`, so its cast to the type
of the local is itself.
-/
theorem LetAssignmentExecution.scalarGroundRead
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {initialMemory : Memory.State}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {sourceState : Runtime.State}
    {identifier : Clight.Ident}
    {block destinationBlock : Block}
    {value : SourceValue}
    {word : Value}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        sourceState initialMemory)
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (destinationLookup :
      targetLocals destination.generatedLocal.binding.identifier =
        some (destinationBlock, destination.generatedLocal.binding.type))
    (absent : targetLocals identifier = none)
    (symbol : (Global.ofProgram program.input).findSymbol identifier = some block)
    (load : initialMemory.load (OnceStatics.slotChunk value) block 0 = some word)
    (related : allocation.ValueRelation value word) :
    Nonempty
      (LetAssignmentExecution program runtime targetLocals targetTemps allocation initialMemory
        destination (.variable identifier valueType) value) := by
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
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar (value := word) byValue destinationLookup
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type word := by
    intro memory
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      (valueTyped.canonicalFor destination.typeEmission
        destination.generatedLocal.typeTranslation related.representation)
  exact ⟨{
    rightValue := word
    evaluateRight :=
      .lvalue (.global absent symbol)
        (dereference_of_load (valueTyped.accessMode_slotChunk surfaceEmission slotLowering) load)
    converted := word
    cast := by
      have typeOf : (Clight.Expr.variable identifier valueType).typeOf =
          destination.generatedLocal.binding.type := destinationType.symm
      rw [typeOf]
      exact casted initialMemory
    block := destinationBlock
    destinationLookup := destinationLookup
    finalMemory := finalMemory
    assignment := assignment
    casted := casted
    valueRelated := related
  }⟩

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

section OnceReadLet

variable
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {value : SourceValue}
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
    (filled : RootFrame.OnceFilled frame program.input rootAllocation value slot cell init)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (preserves : LetPreservesWith invariant primitives declaration)

include valueShape valueTyped surfaceEmission slotLowering readName notCurrent infoRequired callMode
    referenceMode parameters onceResolution cellIdentifiers slotResolution cellResolution
    initResolution notLocal namesNodup onceMember separated stateOffset filled reads preserves

omit preserves in
/--
`onceReadLet_entryPremise` from one source fact to another: at its premises other than
`preserves`, with the fact `invariant` at the `let` and the fact `nextInvariant` at its
continuation, when every evaluation of the value of the `let` from a source state of `invariant`,
followed by the write of the destination, ends in a source state of `nextInvariant` (`letSteps`), a
recursive simulation of the continuation at `nextInvariant` and the entry premise `nextPremise`
extends to the `let` at `invariant` and the entry premise `premise`. `onceReadLet_entryPremise` is
its instance `nextInvariant := invariant`, with `letSteps` from `LetPreservesWith.holds`.
-/
theorem onceReadLetStep_entryPremise
    {nextInvariant : Option (Runtime.State → Prop)}
    {premise nextPremise : BlockAllocation → Runtime.State → Memory.State → Prop}
    (callKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          premise allocation sourceState memory → premise laterAllocation sourceState laterMemory)
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            sourceState memory destination value),
        premise outcome.laterAllocation sourceState outcome.callMemory →
          nextPremise outcome.laterAllocation (sourceState.write declaration.fvarId value)
            outcome.finalMemory)
    (letSteps :
      ∀ ⦃state evaluatedState : Runtime.State⦄ ⦃value : Runtime.Value⦄,
        InvariantHolds invariant state →
          EvalLet (Runtime.model primitives) state declaration.type declaration.value
              evaluatedState value →
            InvariantHolds nextInvariant
              ((Runtime.model primitives).write evaluatedState declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith frame nextInvariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [nextPremise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      [premise] :=
  intro_entryPremise fun {loweringState targetTemps allocation targetMemory sourceState} premises
      located entryHolds sourceTyped holds rootExtension preserved sourceExecution => by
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
    obtain ⟨evaluated_eq, result_eq⟩ := reads call
    subst evaluatedState
    subst result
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
    obtain ⟨slotBlock, cellBlock, initBlock, target, slotSymbol, cellSymbol, initSymbol,
        slotValid, cellValid, slotLoad, cellLoad, related⟩ := filled rootExtension preserved
    have relation := located.entry.invariant.state
    have absent : ∀ identifier ∈ [ids.once, slot, cell, init], targetLocals identifier = none :=
      fun identifier member =>
        ClightSemantics.FunctionEntry1LocalAllocation.elim
          located.entry.invariant.localEntry.functionAllocation
            (·.localAbsent (notLocal identifier member))
    let resolution :=
      typedOnceResolution (runtime := runtime) targetMemory targetLocals namesNodup onceMember
        (absent _ (by simp))
    have arguments :=
      typedOnceReadArguments_evaluation (ids := ids) (valueType := valueType)
        (temps := targetTemps) (memory := targetMemory)
        (absent _ (by simp)) (absent _ (by simp)) (absent _ (by simp)) slotSymbol cellSymbol
        initSymbol
    have castSelf :
        ∀ later : Memory.State,
          Scalar.cast (Memory.scalarContext program.composites) target valueType valueType later =
            some target :=
      fun _ => Scalar.cast_canonical _
        (valueTyped.canonicalFor surfaceEmission slotLowering related.representation)
    obtain ⟨callMemory, callPreservation, steps⟩ :=
      typedOnceReadStatement_warm (temporary := fresh.identifier) (caller := lowered.function)
        (slotOffset := Offset.zero) (cellOffset := Offset.zero)
        (valueTyped.accessMode_slotChunk surfaceEmission slotLowering) separated stateOffset
        slotValid cellValid cellLoad slotLoad castSelf resolution arguments
    obtain ⟨laterAllocation, extension, _sourceNext, laterRelation⟩ :=
      relation.preserveTarget callPreservation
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
          destinationBlock (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield target finalMemory := by
      simpa [clightModel] using assignResult
    have casted :
        ClightSemantics.CastedValue (clightModel program runtime)
          destination.generatedLocal.binding.type target := by
      intro memory
      exact Scalar.cast_canonical (Memory.scalarContext program.composites)
        (valueTyped.canonicalFor destination.typeEmission
          destination.generatedLocal.typeTranslation related.representation)
    let outcome :
        LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
          sourceState targetMemory destination value :=
      { resultValue := target
        laterAllocation
        callMemory
        finalMemory
        block := destinationBlock
        initialRelation := relation
        allocationExtension := extension
        frame := callPreservation.preservesReservedBlocks
          (fun _ ⟨_, _, lookup⟩ => relation.callerLocals.blockValid lookup)
        destinationLookup
        assignment := concreteAssignment
        valueRelated := BlockAllocation.ValueRelation.transport extension related
        byValue
        casted
        evaluatedRead_eq := fun _ => rfl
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
    have childLocated := located.afterLetCall notTail emission lowering labels outcome
    have childTyped :
        SourceStateTyped directContext (sourceState.write declaration.fvarId value) :=
      sourceTyped.writeEmitted destination.localEmission destination.typeEmission valueTyped
    obtain ⟨child⟩ :=
      nextRecursive.elim_entryPremise premises childLocated
        (storeKeeps outcome (callKeeps relation extension callPreservation entryHolds))
        childTyped (letSteps holds valueStep)
        (rootExtension.trans extension)
        ((preserved.existing premises callPreservation).assignLocation
          (assignedMemory := finalMemory) premises destinationLookup concreteAssignment)
        nextExecution
    have destinationExprType :
        (ToClight.localExpr destination.generatedLocal.binding).typeOf =
          destination.generatedLocal.binding.type := by
      rw [ToClight.localExpr, destination.generatedLocal.kind]
      rfl
    obtain ⟨traces, run⟩ :=
      steps (ToClight.localExpr destination.generatedLocal.binding)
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
`onceReadLet` at the entry premises `premise` and `nextPremise`: from the premises of
`onceReadLet`, a recursive simulation `LocatedRecursiveWith` of the continuation `next` at the
entry premise `nextPremise` extends to the `let` at `premise`, when the warm path of the call keeps
`premise` (`callKeeps`: from a related world, source state and memory to every world that extends
it, at the same source state, and every memory that keeps its existing blocks) and the store of the
read value takes `premise` to `nextPremise` (`storeKeeps`: from the world, the source state and the
memory after the call of a `LetCallOutcome` to its final memory and the source state with the value
written).
It is `onceReadLetStep_entryPremise` at `nextInvariant := invariant`.
-/
theorem onceReadLet_entryPremise
    {premise nextPremise : BlockAllocation → Runtime.State → Memory.State → Prop}
    (callKeeps :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄,
        GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
            sourceState memory →
          allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          premise allocation sourceState memory → premise laterAllocation sourceState laterMemory)
    (storeKeeps :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : Runtime.State⦄ ⦃memory : Memory.State⦄
        ⦃loweringState : ToClight.State⦄
        ⦃destination : LetLocal directContext LP64ClightContext.context loweringState declaration⦄
        (outcome :
          LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
            sourceState memory destination value),
        premise outcome.laterAllocation sourceState outcome.callMemory →
          nextPremise outcome.laterAllocation (sourceState.write declaration.fvarId value)
            outcome.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root [nextPremise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root
      [premise] :=
  onceReadLetStep_entryPremise valueShape valueTyped surfaceEmission slotLowering readName
    notCurrent infoRequired callMode referenceMode parameters onceResolution cellIdentifiers
    slotResolution cellResolution initResolution notLocal namesNodup onceMember separated
    stateOffset filled reads callKeeps storeKeeps (fun _ _ _ holds step => preserves.holds holds
    step) nextRecursive

/--
A once read `let x := c` (`fap c #[]`, `c` not the current function) at an IR type whose
closed-term read is the once function `onceName` (`lean_obj_once` for the object types,
`lean_uint8_once` to `lean_usize_once`, `lean_float32_once` and `lean_float_once` for the scalar
types; `EmitC.Direct.closedTermReadName`) extends a recursive simulation `LocatedRecursiveWith` of
its continuation `next` at every root frame, invariant, result relation and Clight tail to the
`let`, for every source value `value` of the IR type (`GeneratedValueType`), when: the IR type
emits as `surface`, which lowers at the LP64 context to the slot type `valueType`; the emitter's
entry `info` of `c` is an ordinary closed-term reference without parameters, whose C names `c`,
`c_once` and `_init_c` resolve to `slot`, `cell` and `init`; `onceName` resolves to `ids.once` and
the cell identifiers of `ids` are those of the context; neither `ids.once` nor these is a
parameter or variable of the lowered function; the program, with pairwise distinct definition
names, defines `ids.once` as the Clight1 once read at `valueType`
(`OnceHeaderClight.clight1TypedFunction`, `onceMember`), whose parameters are pairwise distinct
and whose cell layout has `state` at offset zero; the once cell of `c` is filled with `value` at
the root of the frame (`RootFrame.OnceFilled`); every call of `c` in `primitives` leaves the state
unchanged and returns `value` (`reads`); and the `let` preserves the invariant (`preserves`). The
step is the call `t = once(&c, &c_once, _init_c);` on its warm path, which returns the content of
the slot and preserves every existing block, followed by `x = t;`.
It is `onceReadLet_entryPremise` at the entry premise `fun _ _ _ => True`, added to
`nextRecursive` (`append_entryPremises`) and dropped (`drop_entryPremise`).
-/
theorem onceReadLet
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  drop_entryPremise (fun _ _ _ _ _ => trivial)
    (onceReadLet_entryPremise (premise := fun _ _ _ => True) valueShape valueTyped surfaceEmission
      slotLowering readName notCurrent infoRequired callMode referenceMode parameters
      onceResolution cellIdentifiers slotResolution cellResolution initResolution notLocal
      namesNodup onceMember separated stateOffset filled reads preserves
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (nextRecursive.append_entryPremises [fun _ _ _ => True]))

end OnceReadLet

/--
A scalar ground read `let x := g` (`fap g #[]`, at an IR type that emits as `surface` and lowers
to `valueType`, `g` not the current function) extends a recursive simulation
`LocatedRecursiveWith` of its continuation `next` at the fact `nextInvariant` and the entry
premise `nextPremise` to the `let` at the fact `invariant` and the entry premise `premise`, at
every root frame, result relation and Clight tail, when: the emitter's entry `info` of `g` is an
ordinary declaration without parameters in the ordinary call and reference modes, whose signature
is at the IR type of the `let` (`signature`) and whose C name resolves to the Clight identifier
`identifier`; `identifier` is no parameter or variable of the lowered function; `(g, identifier)`
is an entry of the table `statics`, placed at the root of the frame at the signatures of the
context (`RootFrame.StaticsPlaced`), so the value of `g` in `statics` has the IR type of the `let`
and its global holds it at the chunk of that value; every call of `g` in `primitives` leaves the
state unchanged and returns that value (`reads`); every evaluation of the value of the `let` from
a source state of `invariant`, followed by the write of the destination, ends in a source state
of `nextInvariant` (`letSteps`); and the store of the read value into the block of `x` turns
`premise` into `nextPremise` (`storeKeeps`). The step is the assignment `x = g;` of the C scalar
that the block of `identifier` holds; it writes only the block of `x`, which is not reserved.
-/
theorem scalarGroundReadLetStep_entryPremise
    {nextInvariant : Option (Runtime.State → Prop)}
    {statics : StaticValues}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .ordinary)
    (parameters : info.signature.params = #[])
    (signature : info.signature.type = declaration.type)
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
  have valueTyped : GeneratedValueType (statics.value name) declaration.type :=
    signature ▸ placed.typed member info infoRequired
  staticReadLetStep_entryPremise valueShape notCurrent
    (fun _ destination =>
      scalarGroundReadLowering destination valueShape surfaceEmission slotLowering
        (valueTyped.accessMode_slotChunk surfaceEmission slotLowering) infoRequired callMode
        referenceMode parameters identifierResolution)
    valueTyped
    (fun _ _ _ _ targetTemps destination _ _ _ relation destinationLookup absent symbol load
        related =>
      LetAssignmentExecution.scalarGroundRead (targetTemps := targetTemps) relation destination
        valueTyped surfaceEmission slotLowering destinationLookup absent symbol load related)
    notLocal member placed reads letSteps storeKeeps nextRecursive

/--
A scalar ground read `let x := g` extends a recursive simulation `LocatedRecursiveWith` of its
continuation `next` at every root frame, invariant, result relation and Clight tail to the `let`,
under the premises of `scalarGroundReadLetStep_entryPremise` at the one fact `invariant`, without
`storeKeeps` and with the `let` preserving `invariant` (`preserves`) in place of `letSteps`: it is
`scalarGroundReadLetStep_entryPremise` at the entry premise `fun _ _ _ => True` and `letSteps`
from `LetPreservesWith.holds`, added to
`nextRecursive` (`append_entryPremises`) and dropped (`drop_entryPremise`).
-/
theorem scalarGroundReadLet
    {statics : StaticValues}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .ordinary)
    (parameters : info.signature.params = #[])
    (signature : info.signature.type = declaration.type)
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
    (scalarGroundReadLetStep_entryPremise (premise := fun _ _ _ => True) valueShape
      surfaceEmission slotLowering notCurrent infoRequired callMode referenceMode parameters
      signature identifierResolution notLocal member placed reads
      (fun _ _ _ holds step => preserves.holds holds step)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
      (nextRecursive.append_entryPremises [fun _ _ _ => True]))

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
