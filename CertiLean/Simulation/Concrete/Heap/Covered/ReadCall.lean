/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.WarmLet
public import CertiLean.Simulation.Concrete.Heap.Covered.Read
public import CertiLean.Simulation.Concrete.Heap.StaticsCall

/-!
# The counted call of a covered body after reads, from caller worlds with warm tables

* `CoveredReadReady.countedClightCallReturnAt`: a generated function whose body is
  `CoveredReadReady` at the tables `pointers` and `cells`, entered at the covered fact, has the
  counted call `CountedClightCallReturnAt` from every caller world where the table of statics is
  placed (`StaticValues.PlacedAt`), the once cells are warm (`OnceStatics.Warm`) and the reserved
  blocks are valid, when every call of a name of the tables returns its value. Each root world of
  the body extends such a caller world, so the tables are placed and the cells filled at it
  (`StaticValues.PlacedAt.transport`, `OnceStatics.Warm.transport`, `RootFrame.OnceFilled.of_warm`)
  and `CoveredReadReady.countedReturnRecursive` gives the simulation of the body
  (`CountedClightCallReturnAt.of_countedReturnRecursive`).
* `CoveredReadReady.countedClightCallReturnAbove`: the same with calls that run only from caller
  worlds of a premise `above` (`CoveredCallRunsAbove`), from every caller world with `above` and
  valid reserved blocks, when `above` passes to later worlds and larger sets of reserved blocks
  (`WarmTransport`, `WarmMono`) and gives the tables placed and warm at the callee; the call above
  is its instance at the placed and warm tables (`CountedClightCallReturnAt.of_imp`).
* `WarmRoot.aboveAt`: a premise with a `WarmRoot` holds at every world and memory reached from the
  root, at the root's reserved blocks and any further ones.
* `CoveredTablesWarm.transport`, `CoveredTablesWarm.keepsPreserveTarget`: the premise survives
  later worlds that keep the reserved blocks, and target activity that keeps every block.

It holds for every program, generated function, pair of tables and covered body.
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
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- The premise of the caller world of a body that reads the tables `pointers` and `cells` with
the values `value`: the statics are placed at the signatures of `context` in `input`, the once
cells are warm, and the reserved blocks are valid. -/
def CoveredTablesWarm (context : Direct.Context) (input : Clight.ProgramInput)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  (StaticValues.mk pointers value).PlacedAt context input reserved allocation memory ∧
    (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm input reserved
      allocation memory ∧
    ∀ block, reserved block → memory.validBlock block

/-- `CoveredTablesWarm` survives a later world that extends the allocation and a later memory that
keeps the reserved blocks. -/
theorem CoveredTablesWarm.transport {context : Direct.Context} {input : Clight.ProgramInput}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {memory laterMemory : Memory.State}
    (warm : CoveredTablesWarm context input pointers cells value reserved allocation memory)
    (extends_ : allocation.Extends laterAllocation)
    (preserves : memory.PreservesReservedBlocks reserved laterMemory) :
    CoveredTablesWarm context input pointers cells value reserved laterAllocation laterMemory :=
  ⟨warm.1.transport extends_ preserves, warm.2.1.transport extends_ preserves,
    fun block member => preserves.validBlock (warm.2.2 block member)⟩

/-- `CoveredTablesWarm` at fixed `reserved` blocks, as a premise on the world, the source state and
the memory, survives target activity that keeps every existing block: the entry premise that the
counted call steps carry next to the counts (`KeepsPreserveTarget`). -/
theorem CoveredTablesWarm.keepsPreserveTarget {context : Direct.Context}
    {input : Clight.ProgramInput} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {reserved : Block → Prop} :
    KeepsPreserveTarget fun allocation (_ : CertiLean.Runtime.State) memory =>
      CoveredTablesWarm context input pointers cells value reserved allocation memory :=
  fun _ extension preservation warm =>
    warm.transport extension (preservation.preservesReservedBlocks warm.2.2)

/-- A premise with a `WarmRoot` at the root holds at every world extending the root world and every
memory preserving the root's reserved blocks, at those blocks together with any `extra` ones. -/
theorem WarmRoot.aboveAt {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {reserved : Block → Prop} {rootAllocation : BlockAllocation} {rootMemory : Memory.State}
    (root : WarmRoot warm reserved rootAllocation rootMemory) {extra : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State}
    (extends_ : rootAllocation.Extends allocation)
    (preserves : rootMemory.PreservesReservedBlocks reserved memory) :
    warm (fun block => extra block ∨ reserved block) allocation memory :=
  root.mono (fun _ => Or.inr) (root.transport _ _ _ _ _ root.root extends_ preserves)

/-- A counted call from the caller worlds of `premise` is one from the caller worlds of every
`stronger` premise. -/
theorem CountedClightCallReturnAt.of_imp {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {premise stronger : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallReturnAt premise program runtime projectionIds function resultTyped
        headroom finalHeadroom arguments state finalState result)
    (imp : ∀ reserved allocation memory, stronger reserved allocation memory →
      premise reserved allocation memory) :
    CountedClightCallReturnAt stronger program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result :=
  fun reserved allocation memory argumentValues relation counts valid holds =>
    run reserved allocation memory argumentValues relation counts valid
      (imp reserved allocation memory holds)

/-- **The counted call of a covered body after reads, with calls from caller worlds of a premise
(compiler IR → C refinement).** For every program of `certified`, every premise `above` of caller worlds that
passes to later worlds and to larger sets of reserved blocks (`transport`, `mono`) and gives the
tables placed and warm at the callee (`tables`), and every generated callee whose body is
`CoveredReadReady` at the tables `pointers` and `cells` from `headroom` to `finalHeadroom`, with
calls of the signatures that are `CoveredCallRunsAbove above`, when every call of a name of the
tables returns its value in `value` and keeps the state (`reads`, `onceReads`) and each cell's value
has the IR type of its entry (`valueTyped`), and the count 1 has room for `headroom` (`bounded`): a
call whose parameters bind to typed `arguments` at the covered fact, and whose body runs to
`result`, has the counted call from the Clight values of the arguments of its non-void parameters
(`nonvoidEntries`) from every caller world with `above` and valid reserved blocks. -/
theorem CoveredReadReady.countedClightCallReturnAbove
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport above) (mono : WarmMono above)
    (runs : CoveredCallRunsAbove above program runtime projectionIds primitives signatures)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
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
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom pointers
        cells headroom owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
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
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  exact CountedClightCallReturnAt.entries_of_countedReturnRecursive callee
    (extra := fun _ _ _ => True)
    (fun _ _ _ holds _ _ _ extension =>
      let moved :=
        transport _ _ _ _ _ holds.1 extension (Memory.State.PreservesReservedBlocks.refl _ _)
      let placed := tables _ _ _ moved
      (ready.countedReturnRecursiveAbove checkedProgramInput directTarget callee.functionNames
        compatibility runs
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
    entryFact execution

/-- **The counted call of a covered body after reads (compiler IR → C refinement).** For every program of
`certified` and every generated callee whose body is `CoveredReadReady` at the tables `pointers`
and `cells` from `headroom` to `finalHeadroom`, with calls of the signatures that are
`CoveredCallRuns`, when every call of a name of the tables returns its value in `value` and keeps
the state (`reads`, `onceReads`), each cell's value has the IR type of its entry (`valueTyped`) and
the count 1 has room for `headroom` (`bounded`): a call whose parameters bind to typed `arguments`
at the covered fact, and whose body runs to
`result`, has the counted call from every caller world with `CoveredTablesWarm`. It is
`CoveredReadReady.countedClightCallReturnAbove` at the placed and warm tables, from all the
arguments (`CountedClightCallReturnAt.allArguments`). -/
theorem CoveredReadReady.countedClightCallReturnAt
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom pointers
        cells headroom owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt
      (CoveredTablesWarm callee.directContext program.input pointers cells value)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (CoveredReadReady.countedClightCallReturnAbove checkedProgramInput callee baseContext_eq
    (above := fun reserved allocation memory =>
      (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
          allocation memory ∧
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    ((StaticValues.PlacedAt.warmTransport _ _ _).and (OnceStatics.Warm.warmTransport _ _))
    ((StaticValues.PlacedAt.warmMono _ _ _).and (OnceStatics.Warm.warmMono _ _)) runs.above
    (fun _ _ _ holds => holds) reads valueTyped onceReads ready bounded typed bound entryFact
    execution |>.allArguments (bindParams_length_eq_of_some bound) callee.parameters_length).of_imp
    fun _ _ _ warm => ⟨⟨warm.1, warm.2.1⟩, warm.2.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime
