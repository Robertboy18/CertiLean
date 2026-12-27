/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Counted.OnceRead
public import CertiLean.Simulation.Concrete.Heap.Covered.Run

/-!
# Covered runs after reads of ground statics and once cells

A covered body (`CoveredRunReady`, `Heap/CoveredRun.lean`) may begin with reads of the tables of
its unit: the ground read `let x := g` of an ordinary constant `g` (`x = l_g;`) and the once read
`let x := c` of a closed term `c` at a filled cell (`lean_obj_once(&c, &c_once, _init_c)` on its
warm path). Each read keeps the source heap and writes a local that no owned local names, so the
covered fact `CoveredFact frame owned` carries over (`OwnedLocalsCovered.write`,
`ChildrenPresent.write`, `State.CascadeHeap.write`).

* `CoveredReadReady … pointers cells headroom owned code`: `code` is a covered body after a run of
  ground reads of the entries of `pointers` and once reads of the entries of `cells`.
* `CoveredReadReady.countedReturnRecursive`: its counted simulation at the covered fact, when the
  table `pointers` is placed at the root of the frame (`StaticValues.PlacedAt`), every cell of
  `cells` is filled at the root (`RootFrame.OnceFilled`), and the calls of the read names in
  `primitives` keep the state and return the read values (as under `Primitives.withWarmCells`).
  The read steps are `countedGroundReadLetRecursive` and `countedOnceReadLetRecursive`, the
  covered body is `CoveredRunReady.countedReturnRecursive`.
* `CoveredReadReady.countedReturnRecursiveAbove`: the same when the calls run only from caller
  worlds of a premise `above` that holds at every world and memory reached from the root
  (`CoveredCallRunsAbove`, `CoveredRunReady.countedReturnRecursiveAbove`);
  `CoveredReadReady.countedReturnRecursive` is its instance at the premise that always holds.

It holds for every program, function, table and covered body.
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

/--
`CoveredReadReady … returnType caller signatures frame finalHeadroom pointers cells headroom owned
code`: `code` is a covered body (`CoveredRunReady`) after a run of reads of the tables of the unit,
each a `let` whose local no owned local names: the ground read `let x := g` of an entry
`(g, identifier)` of `pointers` (an ordinary declaration without parameters at an object type
whose reference mode is not `closedTerm`, as `BodyReadyWith.groundRead`), and the once read
`let x := c` of an entry `(c, type, slot, cell)` of `cells` at the IR type `type` of `x` (as
`BodyReadyWith.onceRead`).
-/
inductive CoveredReadReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Nat → List FVarId → Code .impure → Prop where
  /-- A covered body. -/
  | covered {headroom : Nat} {owned : List FVarId} {code : Code .impure}
      (ready :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned code) :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned code
  /-- The ground read `let x := g` of an entry `(g, identifier)` of `pointers`. -/
  | groundRead {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {info : Direct.FunctionInfo}
      {identifier : Clight.Ident}
      (member : (name, identifier) ∈ pointers)
      (valueShape : declaration.value = .fap name #[])
      (objectType : Direct.isObjectType declaration.type = true)
      (notCurrent : (directContext.currentFunction == name) = false)
      (infoRequired : Direct.requireFunction directContext name = .ok info)
      (callMode : info.callMode = .ordinary)
      (referenceMode : info.referenceMode ≠ .closedTerm)
      (parameters : info.signature.params = #[])
      (signatureObject : Direct.isObjectType info.signature.type = true)
      (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
      (notLocal : identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- The once read `let x := c` of an entry `(c, type, slot, cell)` of `cells`. -/
  | onceRead {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {name : Name} {info : Direct.FunctionInfo} {onceName : String}
      {surface : Surface.CType} {valueType : Clight.CType} {ids : OnceHeaderClight.Identifiers}
      {slot cell init : Clight.Ident}
      (member : (name, declaration.type, slot, cell) ∈ cells)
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
          identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst)
      (onceMember :
        (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
          program.input.definitions)
      (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
      (stateOffset :
        FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
          some (Offset.zero, .full))
      (initDefined : init ∈ program.input.definitions.map Prod.fst)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)

/-- Soundness of `CoveredReadReady` from caller worlds with a premise: a counted simulation from
`headroom` to `finalHeadroom` at the covered fact, for every program of `certified`, under the
premises of `CoveredRunReady.countedReturnRecursiveAbove` (calls that run from the caller worlds of
`above`, which holds at every world and memory reached from the root), when the table `pointers`
with the values `staticValue` is placed at the root (`placed`), every cell of `cells` holds the
value `value` of its name at the root (`filled`, at that value's IR type, `valueTyped`), every
call of a read name in `primitives` keeps the state and returns its value (`reads`, `onceReads`),
and the count 1 has room for `headroom` (`bounded`). -/
theorem CoveredReadReady.countedReturnRecursiveAbove
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRunsAbove above program runtime projectionIds primitives signatures)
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
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom pointers cells headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code := by
  induction ready with
  | covered ready =>
      exact ready.countedReturnRecursiveAbove checkedProgramInput directTarget functionNames
        compatibility runs aboveAt bounded
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal fresh _ nextRecursive =>
      exact LocatedEntryRelation.countedGroundReadLetRecursive
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        placed (reads _ member)
        (fun holds => ⟨holds.1.write fresh, holds.2.1.write _ _, holds.2.2.write _ _⟩)
        nextRecursive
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
        (onceReads _ member)
        (fun holds => ⟨holds.1.write fresh, holds.2.1.write _ _, holds.2.2.write _ _⟩)
        nextRecursive

/-- Soundness of `CoveredReadReady`: a counted simulation from `headroom` to `finalHeadroom` at the
covered fact, for every program of `certified`, under the premises of
`CoveredRunReady.countedReturnRecursive`, when the table `pointers` with the values `staticValue`
is placed at the root (`placed`), every cell of `cells` holds the value `value` of its name at the
root (`filled`, at that value's IR type, `valueTyped`), every call of a read name in
`primitives` keeps the state and returns its value (`reads`, `onceReads`), and the count 1 has room
for `headroom` (`bounded`). It is
`CoveredReadReady.countedReturnRecursiveAbove` at the premise that always holds. -/
theorem CoveredReadReady.countedReturnRecursive
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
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
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredReadReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom pointers cells headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code :=
  ready.countedReturnRecursiveAbove checkedProgramInput directTarget functionNames compatibility
    (runs.above (above := fun _ _ _ => True)) (fun _ _ => trivial) placed reads namesNodup
    valueTyped filled onceReads bounded

end CertiLean.CompCert.V318.Concrete.Runtime
