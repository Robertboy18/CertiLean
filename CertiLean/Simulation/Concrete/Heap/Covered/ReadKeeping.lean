/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.Keeping
public import CertiLean.Simulation.Concrete.Heap.Covered.Read
public import CertiLean.Simulation.Concrete.Heap.Covered.ReadModule
public import CertiLean.Simulation.Concrete.Heap.PersistentRead

/-!
# Covered runs after reads that keep a fact of the source state

`CoveredReadReady.countedReturnRecursiveAbove` (`Heap/CoveredRead.lean`) simulates a covered body
after reads of the tables of its unit at the covered fact. The reads keep the source heap and write
a local, so a fact `keeps` that every step of a covered body keeps (`CoveredKeeps`) holds along the
reads too, and the simulation holds at the covered fact together with `keeps`, with the calls of
the body run from the source states where `keeps` holds (`CoveredCallRunsAboveWith`).

* `CoveredReadReady.countedReturnRecursiveAboveWith`: the counted simulation of every covered body
  after reads at the covered fact together with `keeps`.
* `CoveredKeeps.and`: two kept facts are kept together.
* `PersistentReadReady.countedReturnRecursiveAboveWith`: the counted simulation of every body of
  `PersistentReadReady` at the covered fact together with the persistence of the tables
  `pointers` and `cells`, with the calls of the covered body run from the source states where the
  tables are persistent. When every primitive keeps the uncounted objects below the next address,
  every step of a covered body keeps the persistence (`CoveredKeeps.persistent`), so it holds at
  every call of the covered body and not only at its entry.
* `PersistentReadReady.countedClightCallReturnAboveWith`: the counted call of a generated function
  whose body is `PersistentReadReady`, from caller worlds of a premise `above` as in
  `CoveredReadReady.countedClightCallReturnAbove`, on every run from a caller state in whose heap
  the value of every entry of `pointers` and `cells` is persistent (binding the parameters keeps
  the heap), with the calls of the body run from the source states where the tables are
  persistent.
* `CoveredCallRunsAboveWith.of_calls`: the calls of the names of `signatures` run from the
  states where `keeps` holds when every such call from such a state has the outcome
  `CoveredCallAbove above`, and the calls keep the call contract.
* `PersistentReadReady.returns`: the source half of a `PersistentReadReady` body, as
  `CoveredReadReady.returns`, from a state where the tables `pointers` and `cells` are
  persistent.

It holds for every program, function, table, body and fact.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}

/-- **Soundness of `CoveredReadReady` at the covered fact together with a kept fact.** For a fact
`keeps` that every step of a covered body keeps (`keeping`) and calls of the names of
`signatures` that run from the source states where `keeps` holds (`runs`), the counted simulation
of `CoveredReadReady.countedReturnRecursiveAbove` holds at the covered fact together with `keeps`.
The reads write a local only (`CoveredKeeps.write`), and the covered body is
`CoveredRunReady.countedReturnRecursiveAboveWith`. -/
theorem CoveredReadReady.countedReturnRecursiveAboveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures)
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom pointers cells headroom owned
        code)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {staticValue value : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CoveredFact frame owned state ∧ keeps state) code := by
  have written :
      ∀ {owned : List FVarId} {declaration : LetDecl .impure} {state : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        (∀ other ∈ owned, other.name ≠ declaration.fvarId.name) →
        CoveredFact frame owned state ∧ keeps state →
        CoveredFact frame owned (state.write declaration.fvarId result) ∧
          keeps (state.write declaration.fvarId result) :=
    fun fresh holds =>
      ⟨⟨holds.1.1.write fresh, holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩,
        keeping.write _ _ holds.2⟩
  induction ready with
  | covered ready =>
      exact ready.countedReturnRecursiveAboveWith keeping checkedProgramInput directTarget
        functionNames compatibility runs aboveAt bounded
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal fresh _ nextRecursive =>
      exact LocatedEntryRelation.countedGroundReadLetRecursive
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        placed (reads _ member) (written fresh) nextRecursive
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined fresh _
      nextRecursive =>
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedEntryRelation.countedOnceReadLetRecursive valueShape (valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
        (onceReads _ member) (written fresh) nextRecursive

/-- Two facts that every step of a covered body keeps are kept together. -/
theorem CoveredKeeps.and {first second : CertiLean.Runtime.State → Prop}
    (keepsFirst : CoveredKeeps primitives first) (keepsSecond : CoveredKeeps primitives second) :
    CoveredKeeps primitives fun state => first state ∧ second state where
  write fvarId value holds :=
    ⟨keepsFirst.write fvarId value holds.1, keepsSecond.write fvarId value holds.2⟩
  increment step holds := ⟨keepsFirst.increment step holds.1, keepsSecond.increment step holds.2⟩
  decrement step holds := ⟨keepsFirst.decrement step holds.1, keepsSecond.decrement step holds.2⟩
  call bounded called holds :=
    ⟨keepsFirst.call bounded called holds.1, keepsSecond.call bounded called holds.2⟩
  allocate info fields bounded holds :=
    ⟨keepsFirst.allocate info fields bounded holds.1,
      keepsSecond.allocate info fields bounded holds.2⟩
  scalarSet bounded step holds :=
    ⟨keepsFirst.scalarSet bounded step holds.1, keepsSecond.scalarSet bounded step holds.2⟩
  usizeSet bounded step holds :=
    ⟨keepsFirst.usizeSet bounded step holds.1, keepsSecond.usizeSet bounded step holds.2⟩

/-- **Soundness of `PersistentReadReady` with the calls run at the persistent tables.** For
primitives whose calls keep the uncounted objects below the next address (`calls`) and calls of
the names of `signatures` that run from the source states where every value of the tables
`pointers` and `cells` is persistent (`runs`), every body of `PersistentReadReady` has the counted
simulation at the covered fact together with that persistence:
`PersistentReadReady.countedReturnRecursiveOf`, where every step of a covered body keeps the
persistence (`CoveredKeeps.persistent`). -/
theorem PersistentReadReady.countedReturnRecursiveAboveWith
    (calls : ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
      {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      primitives.call name arguments state state' result → state.KeepsBelow state')
    {pointers : List (Name × Clight.Ident)} {staticValue : Name → SourceValue}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsAboveWith
        (fun state => (∀ entry ∈ pointers, state.Persistent (staticValue entry.1)) ∧
          ∀ entry ∈ cells, state.Persistent (value entry.1))
        above program runtime projectionIds primitives signatures)
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom pointers cells headroom owned
        code)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CoveredFact frame owned state ∧
        (∀ entry ∈ pointers, state.Persistent (staticValue entry.1)) ∧
          ∀ entry ∈ cells, state.Persistent (value entry.1))
      code :=
  have keeping := (CoveredKeeps.persistent pointers (fun entry => staticValue entry.1) calls).and
    (CoveredKeeps.persistent cells (fun entry => value entry.1) calls)
  ready.countedReturnRecursiveOf
    (keeps := fun state => (∀ entry ∈ pointers, state.Persistent (staticValue entry.1)) ∧
      ∀ entry ∈ cells, state.Persistent (value entry.1))
    keeping (fun holds => holds)
    (fun ready bounded => ready.countedReturnRecursiveAboveWith keeping runs checkedProgramInput
      directTarget functionNames compatibility aboveAt placed reads namesNodup valueTyped filled
      onceReads bounded)
    checkedProgramInput directTarget placed reads namesNodup valueTyped filled onceReads
    functionNames compatibility runs aboveAt bounded

/-- **The counted call of a covered body after owned reads, with the calls of the body run at the
persistent tables (compiler IR → C refinement).** For every program of `certified`, primitives whose calls
keep the uncounted objects below the next address (`calls`), every premise `above` of caller
worlds as in `CoveredReadReady.countedClightCallReturnAbove`, calls of the names of `signatures`
that run from the source states where every value of the tables `pointers` and `cells` is
persistent (`runs`), and every generated callee whose body is `PersistentReadReady` at these
tables from `headroom` to `finalHeadroom`: a call whose parameters bind to typed `arguments` at
the covered fact, from a caller state in whose heap the value of every entry of `pointers` and
`cells` is persistent (`persistent`), and whose body runs to `result`, has the counted call from
the Clight values of the arguments of its non-void parameters (`nonvoidEntries`) from every caller
world with `above` and valid reserved blocks. The binding of the parameters keeps
the heap (`State.heap_next_of_bindParams`), so the values stay persistent at the entry of the
body. -/
theorem PersistentReadReady.countedClightCallReturnAboveWith
    (calls : ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
      {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      primitives.call name arguments state state' result → state.KeepsBelow state')
    {pointers : List (Name × Clight.Ident)} {value : Name → SourceValue}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (runs :
      CoveredCallRunsAboveWith
        (fun state => (∀ entry ∈ pointers, state.Persistent (value entry.1)) ∧
          ∀ entry ∈ cells, state.Persistent (value entry.1))
        above program runtime projectionIds primitives signatures)
    (callee : GeneratedCallee program runtime)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      PersistentReadReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom pointers
        cells headroom owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (transport : WarmTransport above) (mono : WarmMono above)
    (tables :
      ∀ reserved allocation memory, above reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
            allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (persistent :
      (∀ entry ∈ pointers, state.Persistent (value entry.1)) ∧
        ∀ entry ∈ cells, state.Persistent (value entry.1))
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt
      (fun reserved allocation memory =>
        above reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have heap_eq := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have keepsEntry : ∀ {read : CertiLean.Runtime.Value}, state.Persistent read →
      entryState.Persistent read := fun persistent =>
    persistent.of_keeps fun _ object lookup uncounted =>
      ⟨object, by rw [heap_eq]; exact lookup, uncounted⟩
  exact CountedClightCallReturnAt.entries_of_countedReturnRecursive callee
    (extra := fun _ _ _ => True)
    (fun _ _ _ holds _ _ _ extension =>
      let moved :=
        transport _ _ _ _ _ holds.1 extension (Memory.State.PreservesReservedBlocks.refl _ _)
      let placed := tables _ _ _ moved
      (ready.countedReturnRecursiveAboveWith calls runs checkedProgramInput
        (by
          rw [directContext_eq]
          exact certified.clight.source.envelope.functionSection.directTarget_eq)
        callee.functionNames
        (programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl)
        (fun extends_ preserves =>
          WarmRoot.aboveAt ⟨transport, mono, moved⟩ extends_ preserves)
        placed.1 reads (definitionNamesNodup_of certified checkedProgramInput) valueTyped
        (fun member _ _ initSymbol =>
          RootFrame.OnceFilled.of_warm placed.2
            (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) holds.2
            initSymbol)
        onceReads bounded).append_entryPremises [fun _ _ _ => True])
    (fun _ _ _ _ _ _ _ _ _ => trivial) bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    ⟨entryFact, fun entry member => keepsEntry (persistent.1 entry member),
      fun entry member => keepsEntry (persistent.2 entry member)⟩
    execution

/-- The calls by `primitives.call` of the names of `signatures` are
`CoveredCallRunsAboveWith keeps above` when every call of a name that `signatures` maps to
`signature` from a state where `keeps` holds has the outcome `CoveredCallAbove above` of
`signature` (`CoveredCallAbove.allArguments`, `CountedClightCallReturnAt.callRunAbove`), and the
calls keep the call contract. -/
theorem CoveredCallRunsAboveWith.of_calls {keeps : CertiLean.Runtime.State → Prop}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (calls :
      ∀ {name : Name} {signature : CountedSignature certified program runtime}
        {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        signatures name = some signature → keeps state →
        primitives.call name values state finalState result →
        CoveredCallAbove above projectionIds signature values state finalState result)
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call) :
    CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures where
  run := fun signature_eq typed entry scope kept allocated call =>
    let ⟨reads, covered⟩ := (calls signature_eq kept call).allArguments
    ⟨reads, fun headroom bounded =>
      ((covered _ entry scope allocated).1 typed headroom bounded).callRunAbove
        fun _ _ _ holds valid => ⟨holds, valid⟩⟩
  contract := contract

/-- The source half of a `PersistentReadReady` body, as `CoveredReadReady.returns`: a run from the
covered fact, a state where every value of the tables `pointers` and `cells` is persistent, and
room for its headroom returns at `Entry` for the result and the frame, in the heap scope, with room
for its final headroom, when the calls of the read names keep the state and return the values of
the tables, none an unboxed scalar (`unscalar`), and every call keeps the uncounted objects below
the next address (`calls`). Each owned read moves the covered fact by
`CoveredFact.write_persistentShared` and keeps `ObjectLocalsBoxed` (`ObjectLocalsBoxed.write`,
`ObjectLocalsBoxed.subset`); a
projection writes a borrowed local (`ObjectLocalsBoxed.write_fresh`), and a scalar literal an owned
local of a scalar type whose value is no heap reference (`scalarLiteralLet_unheaped`); the nodes of
a covered body move the facts as in `CoveredRunReady.returns`, and keep the persistence of the
tables: an increment by `Increment.keepsUncounted`, an allocation by
`State.allocateConstructor_keepsUncounted`, a store by `KeepsBelow` of its step and a call by
`calls`. -/
theorem PersistentReadReady.returns {staticValue value : Name → SourceValue}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (calls :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        primitives.call name arguments state state' result → state.KeepsBelow state')
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (unscalar :
      (∀ entry ∈ pointers, ∀ scalar, staticValue entry.1 ≠ .scalar scalar) ∧
        ∀ entry ∈ cells, ∀ scalar, value entry.1 ≠ .scalar scalar)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {returnType : Expr} {caller : Clight.Function}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (ready :
      PersistentReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned code)
    (fact : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (persistent :
      (∀ entry ∈ pointers, state.Persistent (staticValue entry.1)) ∧
        ∀ entry ∈ cells, state.Persistent (value entry.1))
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true →
        ∀ scalar, result ≠ .scalar scalar) := by
  induction ready generalizing state with
  | covered ready =>
      exact ready.returns contract (fun entry member {_ _ _ _} call => (reads entry member call).1)
        (fun entry member {_ _ _ _} call => (onceReads entry member call).1) fact boxed fits
        bounded execution
  | groundRead member valueShape _ _ _ _ _ _ _ _ _ fresh _ ih =>
      obtain ⟨evaluatedState, read, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, called⟩ := Source.evalLet_fap_inv evaluation
      obtain ⟨rfl, rfl⟩ := reads _ member called
      exact ih (fact.write_persistentShared fresh (persistent.1 _ member) _)
        ((boxed.write fun same _ => absurd same (unscalar.1 _ member _)).subset
          fun _ found => by
            rcases List.mem_append.mp found with copy | rest
            · exact (List.eq_of_mem_replicate copy) ▸ List.mem_cons_self
            · exact rest)
        persistent
        (fits.write _ _) bounded nextExecution
  | onceRead member valueShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fresh _ ih =>
      obtain ⟨evaluatedState, read, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, called⟩ := Source.evalLet_fap_inv evaluation
      obtain ⟨rfl, rfl⟩ := onceReads _ member called
      exact ih (fact.write_persistentShared fresh (persistent.2 _ member) _)
        ((boxed.write fun same _ => absurd same (unscalar.2 _ member _)).subset
          fun _ found => by
            rcases List.mem_append.mp found with copy | rest
            · exact (List.eq_of_mem_replicate copy) ▸ List.mem_cons_self
            · exact rest)
        persistent
        (fits.write _ _) bounded
        nextExecution
  | projection _ _ _ valueShape _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, _, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      cases projection
      exact ih ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write_fresh fresh) persistent (fits.write _ _) bounded nextExecution
  | scalarLiteral _ literalRefinement valueShape scalarLiteral fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ :=
        scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) persistent (fits.write _ _) bounded
        nextExecution
  | natural _ _ _ literalRefinement valueShape range _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have unscalar : ∀ scalar, value ≠ .scalar scalar := by
        rw [valueShape] at evaluation
        cases literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation) with
        | natImmediate => nofun
        | natMPZ large =>
            rw [CertiLean.Runtime.smallNatBound_lean64] at large
            exact absurd (Nat.lt_trans range (by decide : UInt32.size < 2 ^ 63))
              (Nat.not_lt.mpr large)
      obtain ⟨rfl, unheaped⟩ := naturalLet_unheaped literalRefinement valueShape range evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun isScalar _ => absurd isScalar (unscalar _)) persistent (fits.write _ _)
        bounded nextExecution
  | boxedScalar _ _ _ valueShape _ _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact ih ⟨fact.1.writeOwnedShared fresh (by nofun) _, fact.2.1.write _ _, fact.2.2.write _ _⟩
        ((boxed.write fun isScalar _ => by cases isScalar).subset fun _ member => by
          rcases List.mem_append.mp member with copy | rest
          · exact (List.eq_of_mem_replicate copy) ▸ List.mem_cons_self
          · exact rest)
        persistent (fits.write _ _) bounded nextExecution
  | @inc headroom owned objectId count check next _ _ _ _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have room : CountsFit count state := fits.mono (Nat.le_add_left count headroom)
      exact ih
        ⟨fact.1.increment read step, fact.2.1.increment step,
          fact.2.2.increment step fun address object references _ lookup single => by
            have own := room address object lookup
            rw [single] at own
            exact own⟩
        (by
          intro id scalar type member idRead lookup
          rw [CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step id] at idRead
          rcases List.mem_append.mp member with member | member
          · obtain rfl := List.eq_of_mem_replicate member
            rw [read] at idRead
            cases idRead
            cases step
          · exact boxed member idRead lookup)
        ⟨fun entry member => (persistent.1 entry member).of_keeps
            (CertiLean.Runtime.Increment.keepsUncounted step),
          fun entry member => (persistent.2 entry member).of_keeps
            (CertiLean.Runtime.Increment.keepsUncounted step)⟩
        (fits.increment step) (by omega) nextExecution
  | persistentInc _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      cases step
      exact ih fact boxed persistent fits bounded nextExecution
  | @reference headroom owned consumed kept declaration next info arguments _ _ _ _ valueShape
      arguments_eq reference objectTypes reorder fresh _ _ _ _ ih =>
      obtain ⟨evaluatedState, allocatedValue, evaluation, letExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have holds :=
        fact.constructorLet valueShape arguments_eq reference objectTypes reorder fresh boxed
          evaluation
      rw [valueShape] at evaluation
      obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
      have keepsAllocation :=
        CertiLean.Runtime.State.allocateConstructor_keepsUncounted (info := info)
          (objectFields := values) (CertiLean.Source.Ownership.Invariant.Entry.below fact.1)
      obtain ⟨later, ⟨laterHolds, laterBoxed, laterPersistent, laterFits⟩, nextExecution⟩ :=
        (ScalarSetChain.strip_chain declaration.fvarId next).exec_tail
          (fact := fun source => CoveredFact frame (declaration.fvarId :: kept) source ∧
            ObjectLocalsBoxed directContext (declaration.fvarId :: kept) source ∧
            ((∀ entry ∈ pointers, source.Persistent (staticValue entry.1)) ∧
              ∀ entry ∈ cells, source.Persistent (value entry.1)) ∧
            CountsFit headroom source)
          (fun holds step => by
            have keepsStore :=
              (step.keepsBelow (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1)).2
            exact ⟨holds.1.scalarSet step, holds.2.1.of_read step.preserves_read,
              ⟨fun entry member => (holds.2.2.1.1 entry member).of_keeps keepsStore,
                fun entry member => (holds.2.2.1.2 entry member).of_keeps keepsStore⟩,
              holds.2.2.2.scalarSet step⟩)
          (fun holds step => by
            have keepsStore :=
              (step.keepsBelow (CertiLean.Source.Ownership.Invariant.Entry.below holds.1.1)).2
            exact ⟨holds.1.usizeSet step, holds.2.1.of_read step.preserves_read,
              ⟨fun entry member => (holds.2.2.1.1 entry member).of_keeps keepsStore,
                fun entry member => (holds.2.2.1.2 entry member).of_keeps keepsStore⟩,
              holds.2.2.2.usizeSet step⟩)
          ⟨holds,
            ((boxed.of_read (CertiLean.Runtime.State.read_allocateConstructor state info
                values)).subset fun _ member =>
              reorder.symm.subset (List.mem_append_right _ member)).write
              (fun isScalar _ => by cases isScalar),
            ⟨fun entry member => (persistent.1 entry member).of_keeps keepsAllocation,
              fun entry member => (persistent.2 entry member).of_keeps keepsAllocation⟩,
            (fits.allocateConstructor bounded info values).write _ _⟩
          letExecution
      exact ih laterHolds laterBoxed laterPersistent laterFits bounded nextExecution
  | @call headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
      resultBoxed _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have objects_eq := signatureObjects_of_eq signature_eq
      have boxedArguments :
          CertiLean.Runtime.ObjectArgumentsBoxed
            (signatureObjects signatures callLet.name).1 values := by
        rw [objects_eq]
        refine CallParameterTypes.objectArgumentsBoxed boxed parameterTypes ?_
          argumentsEvaluation
        intro id member
        rw [arguments_eq] at member
        obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
        cases same
        exact ownedIds _ otherMember
      rw [arguments_eq] at argumentsEvaluation
      obtain ⟨ownedValues, allocated⟩ :=
        coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) fact
          argumentsEvaluation
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      have keepsCall :=
        (calls called (CertiLean.Source.Ownership.Invariant.Entry.below fact.1)).2
      obtain ⟨covered, children, cascade, fits', reads, boxedResult⟩ :=
        (fact.1.perm reorder).call_frame contract flags_eq fact.2 fits ownedValues allocated
          boxedArguments bounded called fresh
      rw [objects_eq] at boxedResult
      exact ih ⟨covered, children, cascade⟩
        (((boxed.of_read reads).subset fun _ member =>
            reorder.symm.subset (List.mem_append_right _ member)).write
          (by
            intro scalar type isScalar lookup
            cases objectResult : Direct.isObjectType signature.callee.declaration.type
            · exact resultBoxed objectResult type lookup
            · exact absurd isScalar (boxedResult objectResult scalar)))
        ⟨fun entry member => (persistent.1 entry member).of_keeps keepsCall,
          fun entry member => (persistent.2 entry member).of_keeps keepsCall⟩
        fits' (by omega) nextExecution

section DelFree

variable {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {owned : List FVarId}
    {code : Code .impure}

/-- **A covered body after table reads has no `del`** (`CoveredRunReady.delFree`). -/
theorem CoveredReadReady.delFree
    (ready : CoveredReadReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
    CertiLean.DelFree code := by
  induction ready with
  | covered ready => exact ready.delFree
  | _ => constructor <;> assumption

/-- **A covered body after persistent reads has no `del`** (`CoveredReadReady.delFree`; the
stores after a constructor by `ScalarSetChain.delFree`). -/
theorem PersistentReadReady.delFree
    (ready : PersistentReadReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
    CertiLean.DelFree code := by
  induction ready with
  | covered ready => exact ready.delFree
  | reference _ _ _ _ _ _ _ _ _ _ _ _ _ free =>
      exact .let ((ScalarSetChain.strip_chain _ _).delFree free)
  | _ => constructor <;> assumption

end DelFree

end CertiLean.CompCert.V318.Concrete.Runtime
