/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.CoveredContract
import CertiLean.Simulation.Concrete.Heap.DecrementOwnedBig

/-!
# Runs of owned locals beside big numbers

`OwnedBigReadyWith … extra bigs Run headroom owned borrowed code`: a body that runs with the owned
locals `owned` and the borrowed locals `borrowed` ready for their release
(`Runtime.OwnedLocalsReady`) and the locals `bigs` bound to big numbers (`State.DropsBig bigs`). It
begins with `let`s of `Nat` literals below `UInt32.size`, of boxed scalars below `2 ^ 31` and of
calls of contract primitives with a scalar result, each of a local that is neither owned nor
borrowed, projections `let y := x.i` of a field of an owned or borrowed local (`y` is then
borrowed) or of a field of any local to a local that is neither owned, borrowed nor in `bigs`,
releases `dec x` of an owned local or of a local of `bigs`, increments `inc x n` of an owned or
borrowed local (the rest runs `n` headroom lower with `n` more owned copies of `x`), reorderings
of the owned locals and `cases` on a byte whose arms are again such bodies, and goes on with a run
of the class `Run` or with the return of a call of a module declaration. `OwnedBigReady … extra
bigs` is the class at the runs of the owned locals without global or once reads
(`OwnedBigReady.LocalsRun`, `LocalsRunReady`).

* `LocatedEntryRelation.countedProjectionLetRecursiveWith`: the counted simulation of a
  projection `let` with a further entry premise `extra` that the call of `lean_ctor_get` and the
  write of the result keep.
* `LocatedEntryRelation.countedIncRecursiveWith`: the counted simulation of a nonpersistent
  increment from the headroom plus its count to the headroom, with a further entry premise `extra`
  that the increment and its count write keep.
* `OwnedBigReady.countedReturnRecursiveOn`: its simulation from the counts, the fact
  `OwnedLocalsReady owned borrowed s ∧ s.DropsBig bigs` and a further invariant `extra` to any
  result relation, from a simulation of its runs and of its returns, for every `extra` that the
  setup of a call, the write of a local, count writes and releases keep.
* `OwnedBigReady.countedReturnRecursiveWith`: its instance at the counts
  (`CountedResultRelation`).
* `OwnedBigReady.countedReturnRecursiveAt`: its instance at the counts and `extra`
  (`ResultRelationAt (WithCounts finalHeadroom extra)`), when the runs keep `extra`;
  `OwnedBigReady.countedReturnRecursiveAt_return` at the run class of the returns
  (`OwnedBigReady.ReturnRun`).
* `OwnedBigReady.countedReturnRecursive_mpzTied`: the same at the tie of the headed ghost of a
  framed ghost.
* `LocatedEntryRelation.countedReturnRecursiveAt`: the return of a local at the counts and an
  invariant `extra` that `TieKeeps` keeps, which holds both at the result.
* `OwnedBigReady.decBig_mpzTied`: the release of a big number at that tie, whose tie premise
  holds by `MpzTied`.
* `OwnedBigReady.callReturnCalls_of_refinesOn`: the callee premise of the return of a call of a
  module declaration at the cost `0`, from calls of the module that refine from the calls of a
  precondition (`CallsRefineOn`) which holds at the fact.
* `GeneratedCallee.ownedBigCallReturn`: the counted call with continuation `stop` of a generated
  callee whose body is such a route at that tie, from its entry fact.
* `OwnedBigCallRefinesAtPrims`: the claim of a declaration outside a module whose body is such a
  route, from the owned parameters outside the big numbers; `ownedBigCallRefinesAtPrims_of`
  proves it from the route at every entry world and entry heap.
* `OwnedBigCallRefinesFromAtPrims`: the same claim from a headroom at the entry to a headroom at
  the return, `OwnedBigCallRefinesAtPrims` at `0 0`; `ownedBigCallRefinesFromAtPrims_of` proves
  it from the route at that pair of headrooms, and `ownedBigCallRefinesAtPrims_of` is its instance
  at `0 0`.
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
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- The run class of `OwnedBigReady`: a run of the owned locals without global or once reads
(`LocalsRunReady` at no pointers and no cells), when no definition of the program is named as a
parameter or variable of `caller`. -/
def OwnedBigReady.LocalsRun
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
    (finalHeadroom : Nat) :
    Nat → List FVarId → List FVarId → Code .impure → Prop :=
  fun headroom owned borrowed code =>
    (∃ strict, LocalsRunReady certified program runtime projectionIds primitives directContext
        returnType finalHeadroom [] [] strict headroom owned borrowed code) ∧
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (caller.parameters ++ caller.variables).map Prod.fst

/-- A body whose owned locals stay ready for their release beside the big numbers of `bigs`, at
every headroom, that goes on with runs of the class `Run`. -/
inductive OwnedBigReadyWith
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
    (finalHeadroom : Nat)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (bigs : List FVarId)
    (Run : Nat → List FVarId → List FVarId → Code .impure → Prop) :
    Nat → List FVarId → List FVarId → Code .impure → Prop where
  /-- A run of the class `Run`. -/
  | run {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
      (ready : Run headroom owned borrowed code) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext
        returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed code
  /-- `let y := f xs; next` of a contract primitive `f` whose results hold no heap reference
  (`ContractLet`), whose typed calls of `f` refine under the counts, the fact and `extra`, of a
  local `y` that is neither owned nor borrowed. -/
  | contractLet {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure}
      (call : ContractLet program directContext caller functions P primitives declaration next)
      (calls :
        ∀ arguments state finalState result,
          typedCalls P primitives.call call.target.name arguments state finalState result →
            ModuleCallRunAt (WithCounts headroom fun allocation state memory =>
                (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧
                    state.DropsBig bigs) ∧
                  extra allocation state memory)
              program runtime projectionIds P functions call.target.name arguments state
              finalState result)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.let declaration next)
  /-- `let y := n; next` of a `Nat` literal `n` below `UInt32.size` with an object type (the C
  code calls `lean_unsigned_to_nat`), when the literal step of the primitives is the concrete
  relation, of a local `y` that is neither owned nor borrowed. -/
  | natural {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : Nat} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.let declaration next)
  /-- A nonpersistent `dec x 1 c false none` of the owned local `x` heading the owned locals,
  emitted as `lean_dec(x)` or `lean_dec_ref(x)`: the rest of the body runs on the other owned
  locals and no borrowed local. -/
  | decOwned {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned [] next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom
        (objectId :: owned) borrowed (.dec objectId 1 check false none next)
  /-- A nonpersistent `dec x 1 c false none` of a local `x` of `bigs`, emitted as `lean_dec(x)`
  or `lean_dec_ref(x)`, when every state of `extra` ties its heap to the headed ghost
  `ghost.headed` (`ties`): the rest of the body runs on the same locals. -/
  | decBig {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure} {ghost : MpzGhost}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (member : objectId ∈ bigs)
      (ties :
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.dec objectId 1 check false none next)
  /-- `cases x` on a local `x` of type `UInt8` lowered to a C `if`, whose alternatives emit no
  join points and are ready on the same locals at the same headroom. -/
  | scalarIf {headroom : Nat} {owned borrowed : List FVarId} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = false)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          OwnedBigReadyWith certified program runtime projectionIds primitives directContext
            returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed
            alternative.getCode) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `cases x` on a `uint8_t` local `x` that takes the general switch route, whose alternatives
  emit no join points and are ready on the same locals at the same headroom. -/
  | scalarSwitch {headroom : Nat} {owned borrowed : List FVarId} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          OwnedBigReadyWith certified program runtime projectionIds primitives directContext
            returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed
            alternative.getCode) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- A reordering of the owned locals. -/
  | perm {headroom : Nat} {owned owned' borrowed : List FVarId} {code : Code .impure}
      (reorder : owned.Perm owned')
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned' borrowed
          code) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed code
  /-- `let y := f xs; return y` of a call of a module declaration `f` on locals `xs` (`ids`),
  whose calls by `primitives.call` from the fact are counted runs of the generated function from
  the headroom plus `cost` to the headroom that keep `extra` (`calls`), when `y` has the
  representation of `returnType` (`ready`) and the headroom is at least `finalHeadroom`. The
  owned locals that the call does not consume are not released, and the fact is not needed after
  the call. -/
  | callReturn {headroom cost : Nat} {owned borrowed : List FVarId}
      {declaration : LetDecl .impure} {ids : List FVarId}
      (callLet : CallLet program directContext caller functions declaration)
      (notTail :
        Direct.isTailCall directContext (.let declaration (.return declaration.fvarId)) = false)
      (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (calls :
        ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
          {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
          CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
              sourceState.DropsBig bigs →
            SourceStateTyped directContext sourceState →
            EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
            primitives.call callLet.name values sourceState evaluatedState result →
            (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
              CountedClightCallRunAbove (fun _ _ _ => True) extra program runtime projectionIds
                callLet.function (fun value => GeneratedValueType value declaration.type)
                (headroom + cost) headroom values sourceState evaluatedState result)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType declaration.fvarId)
      (le : finalHeadroom ≤ headroom) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run (headroom + cost) owned borrowed
        (.let declaration (.return declaration.fvarId))
  /-- `let x := lean_box(index)` of a boxed scalar `index < 2 ^ 31` in an object type, at a
  local fresh for the owned and borrowed locals: the rest of the body runs on the same locals. -/
  | boxedScalar {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.let declaration next)
  /-- `let y := x.i` (`oproj`) of a field of an owned or borrowed local `x` in an object type, at
  the projection identifiers of the generated-main inline header, at a local fresh for the owned
  locals and the big numbers: the rest of the body runs with `y` borrowed. -/
  | projection {headroom : Nat} {owned borrowed : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBigs : ∀ other ∈ bigs, other.name ≠ declaration.fvarId.name)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned
          (declaration.fvarId :: borrowed) next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.let declaration next)
  /-- `let y := x.i` (`oproj`) of a field of any local `x` in an object type, at the projection
  identifiers of the generated-main inline header, at a local fresh for the owned and the borrowed
  locals and the big numbers: the rest of the body runs on the same locals, none of which is `y`. -/
  | untrackedProjection {headroom : Nat} {owned borrowed : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ declaration.fvarId.name)
      (freshBigs : ∀ other ∈ bigs, other.name ≠ declaration.fvarId.name)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom owned borrowed
          next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run headroom owned borrowed
        (.let declaration next)
  /-- A nonpersistent `inc x n c false` by any `n ≤ LEAN_RC_INC_MAX` of an owned or borrowed
  local `x`, emitted as `lean_inc`, `lean_inc_ref` or their `_n` forms, when the pair of a source
  increment and its count write keeps `extra` (`extraIncrement`): the rest of the body runs `n`
  headroom lower with `n` more owned copies of `x`. -/
  | increment {headroom : Nat} {owned borrowed : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (directTarget : directContext.target = Surface.TargetModel.lp64)
      (small : count ≤ 0x10000)
      (source : objectId ∈ owned ∨ objectId ∈ borrowed)
      (extraIncrement : KeepsIncrementZero extra)
      (nextReady :
        OwnedBigReadyWith certified program runtime projectionIds primitives directContext
          returnType caller finalHeadroom P functions extra bigs Run headroom
          (List.replicate count objectId ++ owned) borrowed next) :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions extra bigs Run (headroom + count) owned borrowed
        (.inc objectId count check false next)

/-- A body whose owned locals stay ready for their release beside the big numbers of `bigs`, at
every headroom, that goes on with a run of the owned locals without global or once reads or with
the return of a call of a module declaration: `OwnedBigReadyWith` at the run class
`OwnedBigReady.LocalsRun`. -/
abbrev OwnedBigReady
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
    (finalHeadroom : Nat)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (bigs : List FVarId) :
    Nat → List FVarId → List FVarId → Code .impure → Prop :=
  OwnedBigReadyWith certified program runtime projectionIds primitives directContext returnType
    caller finalHeadroom P functions extra bigs
    (OwnedBigReady.LocalsRun certified program runtime projectionIds primitives directContext
      returnType caller finalHeadroom)

variable {certified :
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
`countedProjectionLetRecursive` (`Heap/Run.lean`) with one further entry premise `extra`, at every
result relation `resultRelation`, Clight tail `clightTail` and lexical root `root`: a
`let y := x.i` (`oproj`) whose result type is an object type extends a simulation of its
continuation `next` under the entry premises `CountsReady headroom`, `nextFact` and `extra` to one
of the `let` under `CountsReady headroom`, `fact` and `extra`, at the projection identifiers of
the generated-main inline header, when `transport` gives `nextFact` after the projection and the
write of `y` from `fact` before it, and `extra` carries over the call of `lean_ctor_get`, which
keeps every existing block, and the assignment of its result to the destination local, from a
located entry of the `let` (`extraTransport`). The counts carry over by
`LetCallOutcome.countsReady`. `certificate`, `composites_eq`, `functionNames` and
`compatibility` are the premises of `projectionLetSimulation`.
-/
theorem LocatedEntryRelation.countedProjectionLetRecursiveWith
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure} {next : Code .impure} {root : Option LexicalRoot}
    {clightTail : List Clight.Statement} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (transport :
      ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
        fact source → source.read objectId = some object →
          CertiLean.Runtime.ObjectProjection index object source source result →
          nextFact (source.write declaration.fvarId result))
    (extraTransport :
      ∀ {loweringState : ToClight.State}
        {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration},
        LocatedEntryRelation program runtime
            Program.GeneratedMainInlineHeader.identifiers.projection directContext
            lowered.function lowered.stringTable functionContinuation loweringState targetLocals
            targetTemps allocation targetMemory sourceJoins sourceState (.let declaration next)
            clightTail root →
          ∀ outcome : LetCallOutcome program runtime
              Program.GeneratedMainInlineHeader.identifiers.projection targetLocals allocation
              sourceState sourceState targetMemory destination value,
            targetMemory.PreservesExistingBlocks outcome.callMemory →
            extra allocation sourceState targetMemory →
              extra outcome.laterAllocation (sourceState.write declaration.fvarId value)
                outcome.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  exact projectionLetSimulation certificate composites_eq functionNames compatibility valueShape
    objectType located sourceTyped sourceExecution
    fun outcome sourceRead projection _ preservation childLocated childTyped nextExecution =>
      nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
        (outcome.countsReady preservation counts rfl) (transport holds sourceRead projection)
        (extraTransport located outcome preservation extraHolds) childTyped
        (rootExtension.trans outcome.allocationExtension)
        ((rootFrame.trans
            (preservation.preservesReservedBlocks fun block member =>
              rootFrame.validBlock (reservedValid block member))).assignLocation
          (assignedMemory := outcome.finalMemory)
          (localsUnreserved outcome.destinationLookup) outcome.assignment)
        nextExecution

/--
`countedIncRecursive` (`Heap/Counted.lean`) with one further entry premise `extra`, at every
result relation `resultRelation`, Clight tail `clightTail` and lexical root `root`: a nonpersistent
increment `inc x n c false` by any `n ≤ LEAN_RC_INC_MAX` extends a simulation of its continuation
`next` under the entry premises `CountsReady headroom`, `nextFact` and `extra` to one of the `inc`
under `CountsReady (headroom + n)`, `fact` and `extra`, when every source increment by `n` of the
value of `x` from a state with `fact` and room for `n` (`CountsFit n`) reaches a state with
`nextFact` (`transport`) and the pair of a source increment and its count write keeps `extra`
(`KeepsIncrementZero`, `extraKeeps`). The step is `exists_incrementStep`; the room of the counts
before it gives `CountsReady headroom` after it (`CountsFit.increment`).
-/
theorem LocatedEntryRelation.countedIncRecursiveWith
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId} {count : Nat} {check : Bool} {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement} {headroom : Nat}
    {fact nextFact : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (small : count ≤ 0x10000)
    (transport :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.Increment value count check false source later →
            CountsFit count source → nextFact later)
    (extraKeeps : KeepsIncrementZero extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.inc objectId count check false next) clightTail root
      (entryPremises :=
        [CountsReady (headroom + count), fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHolds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceValue, laterState, valueRead, incrementStep, nextExecution⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp sourceExecution
  have step :
      CertiLean.Runtime.Increment sourceValue count check false sourceState laterState :=
    incrementStep
  obtain ⟨_, childLocated, laterZero, laterTyped, callFrame, keeps, extend⟩ :=
    exists_incrementStep (certified := certified)
      (executionContinuation := executionContinuation) includes checkedProgramInput header
      directTarget functionNames small located (counts.mono (Nat.zero_le _)) sourceTyped valueRead
      step
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterZero.of_zero ((CountsFit.of_countsReady counts).increment step))
      (transport holds valueRead step
        ((CountsFit.of_countsReady counts).mono (Nat.le_add_left count headroom)))
      (keeps extra extraKeeps extraHolds) laterTyped rootExtension
      (rootFrame.trans (callFrame reserved allocationAvoids)) nextExecution
  exact extend child

/-- Soundness of `OwnedBigReady` at any result relation: a simulation from `headroom` at the
fact `OwnedLocalsReady owned borrowed s ∧ s.DropsBig bigs` and the further entry premise `extra`
to the result relation `result` of the call continuation, for every program of `certified`, from
a simulation of each run of the owned locals (`runs`) and of each return of a local ready at
`returnType` from a headroom of at least `finalHeadroom` (`returns`), when `extra` is kept by the
setup of a call (`extraPreserve`), by the write of a source local with the assignment of a local
block (`extraKeeps`), by count writes (`extraDecrement`) and by releases (`extraRelease`). A
contract call is `countedCallLetRecursiveWith_of_lowering` and a `Nat` literal is
`countedNaturalLetRecursiveWith`; both write a value that is not a heap reference to a local that
is neither owned nor borrowed, which keeps the owned locals (`OwnedLocalsReady.writeFresh`) and
the big numbers (`State.DropsBig.write`). A release of an owned local is
`countedDecOwnedRecursiveWith` and one of a big number `countedDecBigRecursiveWith`. An increment
of an owned or borrowed local is `countedIncRecursiveWith`, which adds owned copies of the local
(`OwnedLocalsReady.increment`, whose room is that of the counts) and keeps the big numbers
(`Increment.keepsBigBelow`, `State.KeepsBigBelow.dropsBig`). A `cases` is
`scalarIfSimulation` or `scalarSwitchSimulation`, which enter the selected arm at the same world,
memory and source state, and a reordering is `OwnedLocalsReady.perm`. The return of a call of a
module declaration is `countedCallLetRecursiveWith_of_lowering` at the fact `True` after the call,
then `returns`. It holds for every program, function, body, list of locals, result relation and
invariant `extra` with these properties. -/
theorem OwnedBigReady.countedReturnRecursiveOn
    {returnType : Expr} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    {result :
      ClightSemantics.Continuation (clightModel program runtime) →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraKeeps : TieKeeps projectionIds extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (runs :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure},
        Run headroom owned borrowed code →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            (FramedResultRelation reserved rootMemory returnType
              (result executionContinuation.callContinuation))
            code
            (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
              CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
                sourceState.DropsBig bigs, extra]))
    (returns :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {headroom : Nat} (fvarId : FVarId),
        ReturnTypeReadiness.ReturnReady directContext returnType fvarId →
          finalHeadroom ≤ headroom →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            (FramedResultRelation reserved rootMemory returnType
              (result executionContinuation.callContinuation))
            (.return fvarId)
            (entryPremises := [CountsReady headroom, fun _ _ _ => True, extra]))
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext
        returnType lowered.function finalHeadroom P functions extra bigs Run headroom owned
        borrowed code) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (result executionContinuation.callContinuation))
      code
      (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
          sourceState.DropsBig bigs, extra]) := by
  induction ready generalizing executionContinuation with
  | run ready => exact runs ready
  | contractLet call calls fresh freshBorrowed _ nextRecursive =>
      exact LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering extraPreserve
        (by
          intro _ _ _ _ _ _ _ outcome kept
          exact extraKeeps.write kept outcome.finalRelation outcome.destinationLookup
            outcome.assignment)
        (above := fun _ _ _ => True) (fun _ _ => trivial) call.target
        call.notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.target.argumentTypes
          (by
            intro argument member erased
            rw [call.arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        call.callLowering
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨reads, run⟩ :=
            calls values sourceState evaluatedState result
              (CallParameterTypes.typedCall (calls := primitives.call) call.parameterTypes
                sourceTyped evaluation called)
              call.target.function call.target.functionLookup
          refine ⟨reads, ?_⟩
          intro reserved allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary _ related counts extraHolds valid argumentsRelated casted
          obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
              finalRelated, ⟨finalCounts, _, finalExtra⟩, valueRelated, typed⟩ :=
            run reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary related ⟨counts, holds, extraHolds⟩ valid argumentsRelated
              casted
          exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
            finalRelated, finalCounts, finalExtra, valueRelated,
            call.resultTyped _ _ _ _ called typed⟩)
        (fun {sourceState evaluatedState value} holds _ evaluation => by
          rw [call.target.value_eq] at evaluation
          obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
          obtain ⟨rfl, unheaped⟩ := call.pure _ _ _ _ called
          exact ⟨holds.1.writeFresh fresh freshBorrowed,
            holds.2.write fun _ _ _ _ heap => absurd heap (unheaped _)⟩)
        nextRecursive
  | natural directContext_eq literalHeader literalRefinement valueShape range objectType fresh
      freshBorrowed _ nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursiveWith (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              naturalLet_unheaped literalRefinement valueShape range evaluation
            exact ⟨holds.1.writeFresh fresh freshBorrowed,
              holds.2.write fun _ _ _ _ heap => absurd heap (unheaped _)⟩)
          (fun located edge kept =>
            extraKeeps.write
              (extraPreserve located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation kept)
              edge.execution.targetExecution.finalRelation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          nextRecursive
  | decOwned includes decrementRefinement header _ nextRecursive =>
      exact LocatedEntryRelation.countedDecOwnedRecursiveWith (closures := false) includes
        decrementRefinement checkedProgramInput header functionNames extraDecrement extraRelease
        extraPreserve (fun freed => nomatch freed) nextRecursive
  | decBig includes decrementRefinement header member ties _ nextRecursive =>
      exact LocatedEntryRelation.countedDecBigRecursiveWith (closures := false) includes
        decrementRefinement checkedProgramInput header functionNames extraDecrement extraRelease
        extraPreserve (fun freed => nomatch freed) member ties nextRecursive
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame execution
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType
        joinPoints located sourceTyped execution fun alternative member _ armLocated
          armExecution =>
          armsRecursive alternative member reservedValid rootAvoids rootBelow localsUnreserved
            armLocated counts holds extraHolds sourceTyped rootExtension rootFrame armExecution
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      exact
        LocatedEntryRelation.scalarSwitchSimulation
          (functionEntry := Clight1FunctionEntry program runtime)
          (executionContinuation := executionContinuation)
          located route discriminantLookup uint8 sourceTyped sourceExecution
          (by
            intro armLoweringState armContinuation armTail tag armCode selection
              armJoins armLocated armExecution armReturn
            obtain ⟨alternative, membership, code_eq⟩ := selectAlt?_mem selection
            subst code_eq
            have armTail_eq : armTail = [] := by
              obtain ⟨surfaceJoins, initialState, finalState, emission, lowering⟩ := armJoins
              have surfaceJoins_eq : surfaceJoins = [] :=
                Except.ok.inj (emission.symm.trans (joinPoints alternative membership))
              subst surfaceJoins_eq
              rw [ToClight.lowerStatements] at lowering
              exact
                (congrArg Prod.fst
                  (Except.ok.inj
                    (show Except.ok ([], initialState) = _ from lowering))).symm
            subst armTail_eq
            have arm := armsRecursive alternative membership
              (executionContinuation := armContinuation)
            rw [armReturn] at arm
            exact arm reservedValid rootAvoids rootBelow localsUnreserved armLocated counts
              holds extraHolds sourceTyped rootExtension rootFrame armExecution)
  | perm reorder _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
      exact nextRecursive reservedValid rootAvoids rootBelow localsUnreserved located counts
        ⟨holds.1.perm reorder, holds.2⟩
  | callReturn callLet notTail arguments_eq calls ready le =>
      exact LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering extraPreserve
        (by
          intro _ _ _ _ _ _ _ outcome kept
          exact extraKeeps.write kept outcome.finalRelation outcome.destinationLookup
            outcome.assignment)
        (above := fun _ _ _ => True) (fun _ _ => trivial) callLet.toCallLetTarget notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
          (by
            intro argument member erased
            rw [arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        (by
          intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
          exact ⟨_, _, callLet.lowering_setup destination argumentsEmission argumentsLength
            argumentsLowering fresh⟩)
        calls (nextFact := fun _ => True) (fun _ _ _ => trivial)
        (returns _ ready le)
  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh
      freshBorrowed _ nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
          valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨holds.1.writeFresh fresh freshBorrowed,
              holds.2.write fun _ _ _ _ heap => nomatch heap⟩)
          (fun located edge kept =>
            extraKeeps.write
              (extraPreserve located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation kept)
              edge.execution.targetExecution.finalRelation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          nextRecursive
  | projection projectionIds_eq certificate composites_eq valueShape objectType source fresh
      freshBigs _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
          functionNames compatibility valueShape objectType
          (fun holds read projection =>
            ⟨holds.1.projection source read projection fresh,
              holds.2.write fun _ member same _ _ => absurd same (freshBigs _ member)⟩)
          (fun located outcome preservation kept =>
            extraKeeps.write
              (extraPreserve located.entry.invariant.state.runtime outcome.allocationExtension
                preservation kept)
              outcome.finalRelation outcome.destinationLookup outcome.assignment)
          nextRecursive
  | untrackedProjection projectionIds_eq certificate composites_eq valueShape objectType fresh
      freshBorrowed freshBigs _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
          functionNames compatibility valueShape objectType
          (fun holds _ _ =>
            ⟨holds.1.writeFresh fresh freshBorrowed,
              holds.2.write fun _ member same _ _ => absurd same (freshBigs _ member)⟩)
          (fun located outcome preservation kept =>
            extraKeeps.write
              (extraPreserve located.entry.invariant.state.runtime outcome.allocationExtension
                preservation kept)
              outcome.finalRelation outcome.destinationLookup outcome.assignment)
          nextRecursive
  | increment includes header directTarget small source extraIncrement _ nextRecursive =>
      exact LocatedEntryRelation.countedIncRecursiveWith includes checkedProgramInput header
        directTarget functionNames small
        (fun holds read step fits =>
          ⟨holds.1.increment source read
              (fun address object _ _ lookup counted => by
                have room := fits address object lookup
                rw [counted] at room
                exact room)
              step,
            (step.keepsBigBelow.dropsBig ⟨holds.1.2.1, holds.2⟩).2⟩)
        extraIncrement nextRecursive

/-- Soundness of `OwnedBigReady`: a counted simulation from `headroom` to `finalHeadroom` at the
fact `OwnedLocalsReady owned borrowed s ∧ s.DropsBig bigs` and the further entry premise
`extra`, for every program of `certified`, when `extra` is kept by the setup of a call
(`extraPreserve`), by the write of a source local with the assignment of a local block
(`extraKeeps`), by count writes (`extraDecrement`) and by releases (`extraRelease`):
`OwnedBigReady.countedReturnRecursiveOn` at the result relation `CountedResultRelation`. A run of
the owned locals is `LocalsRunReady.countedReturnRecursive`, which needs neither the big numbers
nor `extra`, and the return after a call of a module declaration is
`LocatedEntryRelation.countedReturnRecursive` at the fact `True`. It holds for every program,
function, body, list of locals and invariant `extra` with these properties. -/
theorem OwnedBigReady.countedReturnRecursiveWith
    {returnType : Expr} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraKeeps : TieKeeps projectionIds extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        lowered.function finalHeadroom P functions extra bigs headroom owned borrowed code) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code
      (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
          sourceState.DropsBig bigs, extra]) :=
  OwnedBigReady.countedReturnRecursiveOn
    (result := fun continuation =>
      CountedResultRelation program runtime primitives projectionIds continuation targetLocals
        rootAllocation finalHeadroom)
    checkedProgramInput functionNames compatibility extraPreserve extraKeeps extraDecrement
    extraRelease
    (fun run => by
      obtain ⟨⟨_, ready⟩, callsNotLocal⟩ := run
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds _
      exact LocalsRunReady.countedReturnRecursive ready checkedProgramInput directTarget
        functionNames compatibility callsNotLocal reservedValid rootAvoids rootBelow
        localsUnreserved located counts holds.1)
    (fun _ ready le => by
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds _
      exact LocatedEntryRelation.countedReturnRecursive (fact := fun _ => True) _ ready le
        reservedValid rootAvoids rootBelow localsUnreserved located counts holds)
    ready

/-- **The return of a local at the counts and an invariant.** `.return fvarId`, ready at
`returnType` (`ReturnReady`), simulates from the counts at `headroom ≥ finalHeadroom`, a fact and
an invariant `extra` that `TieKeeps` keeps, at the result relation
`ResultRelationAt (WithCounts finalHeadroom extra)`: at the return, a world that extends the root
world relates the states and the returned value and holds the counts at `finalHeadroom` and
`extra` after the release of the local blocks of the frame (`TieKeeps.freeListCounts`). It is
`LocatedEntryRelation.countedReturnRecursive` with `extra` kept to the result, for every program,
function, local, fact and invariant `extra` that `TieKeeps` keeps. -/
theorem LocatedEntryRelation.countedReturnRecursiveAt
    {returnType : Expr} {headroom finalHeadroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds extra) (fvarId : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
    (le : finalHeadroom ≤ headroom) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.return fvarId)
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro _ _ _ localsUnreserved loweringState targetTemps allocation targetMemory sourceState located
    counts _ extraHolds sourceTyped rootExtension rootFrame sourceExecution
  obtain ⟨sourceValue, sourceRead, rfl⟩ :=
    (Exec.return_iff _ _ _ _ _).mp sourceExecution
  rcases
      located.entry.returnLeafResourcesOf (primitives := primitives)
        (functionEntry := Clight1FunctionEntry program runtime)
        (continuation := executionContinuation)
        (resultRelation := ResultRelationAt (WithCounts finalHeadroom extra) program runtime
          primitives projectionIds executionContinuation.callContinuation targetLocals
          rootAllocation)
        sourceTyped sourceRead fun cleanup valueRelated =>
          ⟨ResultRelation.returned rootExtension cleanup.state valueRelated,
            fun _ _ _ _ _ returned returning => by
              cases returned
              cases returning
              exact ⟨_, rootExtension, cleanup.state, valueRelated,
                keeps.freeListCounts ⟨counts.mono le, extraHolds⟩ cleanup.state
                  (fun _ member => localBlock_of_mem_blocksOfLocals member)
                  cleanup.freeLocals⟩⟩ with
    ⟨resources⟩
  have frame :
      rootMemory.PreservesReservedBlocks reserved resources.targetMemory :=
    rootFrame.freeList (ranges := blocksOfLocals program.composites targetLocals)
      (memory := targetMemory) (freed := resources.targetMemory)
      (fun range member => by
        obtain ⟨_, _, lookup⟩ := localBlock_of_mem_blocksOfLocals member
        exact localsUnreserved lookup)
      resources.freeLocals
  have typed : GeneratedValueType sourceValue returnType := by
    obtain ⟨localType, _, lookup, localEmission, returnEmission⟩ := ready
    obtain ⟨sourceType, sourceLookup, sourceValueTyped⟩ := sourceTyped sourceRead
    rw [lookup] at sourceLookup
    cases sourceLookup
    exact sourceValueTyped.ofSameEmission (returnEmission.trans localEmission.symm)
  exact
    ⟨ReturnLeafResources.recursive
      (resultRelation :=
        FramedResultRelation reserved rootMemory returnType
          (ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives
            projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      { resources with
        resultRelated := ⟨resources.resultRelated, fun _ _ _ returning => by
          cases returning
          exact frame, fun _ _ returned => by
          cases returned
          exact typed⟩ }
      []⟩

/-- **Owned-big bodies keep an invariant to the result.** An `OwnedBigReadyWith` body at a run
class `Run` simulates from the counts, the fact and an invariant `extra` to the result relation
`ResultRelationAt (WithCounts finalHeadroom extra)`, which holds the counts and `extra` at the
return, when every run of `Run` does (`runs`) and `extra` is kept by the setup of a call, the
write of a local, count writes and releases: `OwnedBigReady.countedReturnRecursiveOn` at that
result relation, with `LocatedEntryRelation.countedReturnRecursiveAt` at the returns. It holds for
every program, function, body, run class and such `extra`. -/
theorem OwnedBigReady.countedReturnRecursiveAt
    {returnType : Expr} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId} {Run : Nat → List FVarId → List FVarId → Code .impure → Prop}
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraKeeps : TieKeeps projectionIds extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (runs :
      ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure},
        Run headroom owned borrowed code →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            (FramedResultRelation reserved rootMemory returnType
              (ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives
                projectionIds executionContinuation.callContinuation targetLocals
                rootAllocation))
            code
            (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
              CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
                sourceState.DropsBig bigs, extra]))
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext
        returnType lowered.function finalHeadroom P functions extra bigs Run headroom owned
        borrowed code) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code
      (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
          sourceState.DropsBig bigs, extra]) :=
  OwnedBigReady.countedReturnRecursiveOn
    (result := fun continuation =>
      ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives projectionIds
        continuation targetLocals rootAllocation)
    checkedProgramInput functionNames compatibility extraPreserve extraKeeps extraDecrement
    extraRelease runs
    (fun fvarId ready le =>
      LocatedEntryRelation.countedReturnRecursiveAt (fact := fun _ => True) extraKeeps fvarId
        ready le)
    ready

/-- The run class of the returns: `return x` of a local `x` with the representation of
`returnType`, at every headroom above `finalHeadroom`. -/
def OwnedBigReady.ReturnRun (directContext : Direct.Context) (returnType : Expr)
    (finalHeadroom : Nat) : Nat → List FVarId → List FVarId → Code .impure → Prop :=
  fun headroom _ _ code =>
    ∃ fvarId, code = .return fvarId ∧
      ReturnTypeReadiness.ReturnReady directContext returnType fvarId ∧ finalHeadroom ≤ headroom

/-- `OwnedBigReady.countedReturnRecursiveAt` at the run class of the returns
(`OwnedBigReady.ReturnRun`), whose `runs` is `LocatedEntryRelation.countedReturnRecursiveAt`: a
body of `let`s, releases, reorderings and `cases` whose every path ends with the return of a local
or of a call of a module declaration keeps `extra` to the result. -/
theorem OwnedBigReady.countedReturnRecursiveAt_return
    {returnType : Expr} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {bigs : List FVarId}
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraKeeps : TieKeeps projectionIds extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      OwnedBigReadyWith certified program runtime projectionIds primitives directContext
        returnType lowered.function finalHeadroom P functions extra bigs
        (OwnedBigReady.ReturnRun directContext returnType finalHeadroom) headroom owned borrowed
        code) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code
      (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
          sourceState.DropsBig bigs, extra]) :=
  OwnedBigReady.countedReturnRecursiveAt checkedProgramInput functionNames compatibility
    extraPreserve extraKeeps extraDecrement extraRelease
    (fun run => by
      obtain ⟨fvarId, rfl, ready, le⟩ := run
      exact LocatedEntryRelation.countedReturnRecursiveAt extraKeeps fvarId ready le)
    ready

/-- `OwnedBigReady.countedReturnRecursiveWith` at the tie `MpzTied ghost.headed entry` of the
headed ghost of a framed ghost (`MpzGhost.Framed.headed`), which the setup of a call keeps
(`MpzGhost.Framed.keepsPreserveTarget`), the write of a source local with the assignment of a
local block keeps (`MpzGhost.Framed.keeps`), and count writes and releases keep
(`MpzGhost.Framed.keepsDecrement`, `MpzGhost.Framed.keepsRelease`). At this tie the premise
`ties` of a release of a big number (`OwnedBigReady.decBig`) holds at `ghost` as the second half
of `MpzTied` (`fun tied => tied.2`). -/
theorem OwnedBigReady.countedReturnRecursive_mpzTied
    {returnType : Expr} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {bigs : List FVarId} {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {headroom : Nat} {owned borrowed : List FVarId} {code : Code .impure}
    (ready :
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        lowered.function finalHeadroom P functions (MpzTied ghost.headed entry) bigs headroom
        owned borrowed code) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code
      (entryPremises := [CountsReady headroom, fun _ sourceState _ =>
        CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
          sourceState.DropsBig bigs, MpzTied ghost.headed entry]) :=
  ready.countedReturnRecursiveWith checkedProgramInput directTarget functionNames compatibility
    (framed.headed.keepsPreserveTarget entry) (framed.headed.keeps projectionIds entry)
    (framed.headed.keepsDecrement entry) (framed.headed.keepsRelease entry)

/-- `OwnedBigReady.decBig` at the tie `MpzTied ghost.headed entry`: its premise `ties` is the
second half of `MpzTied` (`fun tied => tied.2`), so the release of a local of `bigs` needs only
the runtime layer, the decrement refinement, the header and `x ∈ bigs`. -/
theorem OwnedBigReady.decBig_mpzTied
    {returnType : Expr} {caller : Clight.Function}
    {finalHeadroom : Nat} {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {bigs : List FVarId} {ghost : MpzGhost} {entry : BlockAllocation} {headroom : Nat}
    {owned borrowed : List FVarId} {objectId : FVarId} {check : Bool} {next : Code .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (member : objectId ∈ bigs)
    (nextReady :
      OwnedBigReady certified program runtime projectionIds primitives directContext returnType
        caller finalHeadroom P functions (MpzTied ghost.headed entry) bigs headroom owned
        borrowed next) :
    OwnedBigReady certified program runtime projectionIds primitives directContext returnType
      caller finalHeadroom P functions (MpzTied ghost.headed entry) bigs headroom owned borrowed
      (.dec objectId 1 check false none next) :=
  .decBig includes decrementRefinement header member (fun tied => tied.2) nextReady

/-- The callee premise `calls` of `OwnedBigReady.callReturn` at the cost `0`, from calls of the
module `P` that refine under the counts at `headroom` and `extra` from the calls of a
precondition `pre` (`refined`, `CallsRefineOn`): at every source state of a fact `fact` from
which the arguments of the call evaluate to values on which `pre` holds (`callsPre`), a call by
`primitives.call` keeps every local read, and the called function runs from `headroom` to
`headroom` and keeps `extra`, with a result of the declaration's type (`resultTyped`). The call
is typed by the parameter types of the declarations named as the callee (`parameterTypes`,
`CallParameterTypes.typedCall`). It holds for every program, module, fact and precondition. -/
theorem OwnedBigReady.callReturnCalls_of_refinesOn
    {caller : Clight.Function} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {declaration : LetDecl .impure}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {fact : CertiLean.Runtime.State → Prop} {headroom : Nat}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts headroom extra) program runtime projectionIds P functions
        primitives.call)
    (callLet : CallLet program directContext caller functions declaration)
    (parameterTypes :
      ∀ d ∈ P, d.name = callLet.name →
        CallParameterTypes directContext callLet.arguments.toList d.params.toList)
    (resultTyped :
      ∀ arguments state finalState result,
        primitives.call callLet.name arguments state finalState result →
          ModuleResultTyped P callLet.name result → GeneratedValueType result declaration.type)
    (callsPre :
      ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
        fact sourceState →
          EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
            pre callLet.name values sourceState) :
    ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
      {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
      fact sourceState → SourceStateTyped directContext sourceState →
        EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
          primitives.call callLet.name values sourceState evaluatedState result →
            (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
              CountedClightCallRunAbove (fun _ _ _ => True) extra program runtime
                projectionIds callLet.function
                (fun value => GeneratedValueType value declaration.type) headroom headroom
                values sourceState evaluatedState result := by
  intro sourceState evaluatedState values result holds sourceTyped evaluation called
  obtain ⟨reads, run⟩ :=
    refined callLet.name values sourceState evaluatedState result
      (CallParameterTypes.typedCall parameterTypes sourceTyped evaluation called)
      callLet.function callLet.functionLookup
  refine ⟨reads, ?_⟩
  intro reserved allocation memory argumentValues callerFunction callerLocals callerTemps
    continuation temporary _ relation counts kept valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      ⟨finalCounts, finalKept⟩, valueRelated, typed⟩ :=
    run (callsPre holds evaluation) reserved allocation memory argumentValues callerFunction
      callerLocals callerTemps continuation temporary relation ⟨counts, kept⟩ valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    finalCounts, finalKept, valueRelated, resultTyped _ _ _ _ called typed⟩

/-- The call of a generated callee whose body `OwnedBigReady` covers at the tie
`MpzTied ghost.headed entry` of the headed ghost of a framed ghost, entered at the fact
`OwnedLocalsReady owned borrowed s ∧ s.DropsBig bigs` (`entryFact`), is a counted call with
continuation `stop` from `headroom` to `finalHeadroom` (`CountedClightCallReturnAt`) from every
caller world whose extensions tie the entry state. It is
`GeneratedCallee.returning_of_bodyRecursiveWith` at the body simulation
`OwnedBigReady.countedReturnRecursive_mpzTied`, entered at the counts
(`CountsReady.of_bindParams`) and the tie. It holds for every program, callee, framed ghost and
entry world. -/
theorem GeneratedCallee.ownedBigCallReturn
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {bigs : List FVarId} {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {headroom finalHeadroom : Nat} {owned borrowed : List FVarId}
    (ready :
      OwnedBigReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function finalHeadroom P functions
        (MpzTied ghost.headed entry) bigs headroom owned borrowed callee.code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact :
      CertiLean.Runtime.OwnedLocalsReady owned borrowed entryState ∧ entryState.DropsBig bigs)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAt
      (fun _ allocation memory =>
        ∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
          memory.PreservesExistingBlocks entryMemory →
            MpzTied ghost.headed entry entryAllocation entryState entryMemory)
      program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have body :
      callee.BodyRecursiveWith projectionIds primitives
        (WithCounts headroom (MpzTied ghost.headed entry))
        (fun sourceState => CertiLean.Runtime.OwnedLocalsReady owned borrowed sourceState ∧
          sourceState.DropsBig bigs)
        (fun entryLocals rootAllocation =>
          CountedResultRelation program runtime primitives projectionIds
            (ClightSemantics.Continuation.stop
              (model := clightModel program runtime)).callContinuation
            entryLocals rootAllocation finalHeadroom)
        result bodyState := by
    intro entryLocals _ rootAllocation reserved rootMemory valid avoids below unreserved
      _ _ _ _ _ located entryReady entryFact
    exact OwnedBigReady.countedReturnRecursive_mpzTied (executionContinuation := .stop)
      (sourceJoins := JoinEnv.empty) (sourceResult := .returned result bodyState)
      framed entry checkedProgramInput directTarget callee.functionNames
      (programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl) ready
      valid avoids below unreserved located entryReady.1 entryFact entryReady.2
  intro reserved allocation memory argumentValues relation counts valid tied related casted
  exact callee.returning_of_bodyRecursiveWith
    (final := fun finalAllocation finalMemory =>
      CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState) finalMemory)
    body
    (fun _ _ target resultRelated => by
      cases target with
      | returning resultValue _ finalMemory =>
          obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
            resultRelated
          exact ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
            fun address object lookup => finalCounts address object lookup, valueRelated⟩
      | _ => cases resultRelated)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    entryFact execution reserved allocation memory argumentValues relation
    (fun entryAllocation entryMemory extension preservation =>
      ⟨counts.of_bindParams relation bound extension preservation,
        tied entryAllocation entryMemory extension preservation⟩)
    valid (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted)
    casted

/-- The claim of a body `code` of a declaration `declaration` outside a module `P` that releases
the owned locals beside the big numbers of `bigs`, at the source primitives `primitives` with the
closed calls of `P`, refined by the Clight function `function` at the runtime
`ContractLayer.extend (base (ghostOf entry entryHeap).headed) (ghostOf entry entryHeap).headed`
of every entry world `entry` and entry heap `entryHeap`: every terminating run of `code`, entered
with arguments of the parameter types bound in the frame `Source.Model.enter state`, at
`OwnedLocalsReady` of the owned parameters outside `bigs` (no borrowed local) and
`State.DropsBig bigs`, is matched by the call of `function` with the continuation `stop` from
every caller world at `CountsReady 0` whose memory the headed ghost
`(ghostOf entry entryHeap).headed` ties to the source heap (`CountedClightCallReturnAt`); the call
returns a value related to the result, of the generated type of the result type, in a world that
extends the first, keeps its reserved blocks and has `CountsReady 0`. -/
def OwnedBigCallRefinesAtPrims (primitives : Runtime.Primitives)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (bigs : List FVarId) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    CertiLean.Runtime.OwnedLocalsReady
        ((CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
          (declaration.params.toList.map (·.fvarId))).filter fun fvarId => !bigs.contains fvarId)
        [] entryState →
    entryState.DropsBig bigs →
    Exec (Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturnAt
      (fun _ allocation memory =>
        MpzTied (ghostOf entry entryHeap).headed entry allocation state memory)
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type) 0 0 arguments state
      (Source.Model.leave state bodyState) result

/-- The claim `OwnedBigCallRefinesAtPrims` from the headroom `headroom` at the entry to the headroom
`finalHeadroom` at the return: every terminating run of `code`, entered as there, is matched by the
call of `function` with the continuation `stop` from every caller world at `CountsReady headroom`
whose memory the headed ghost ties to the source heap, and the call returns a related value in a
world that extends the first, keeps its reserved blocks and has `CountsReady finalHeadroom`
(`CountedClightCallReturnAt … headroom finalHeadroom`). At `headroom > 0` the caller leaves room
for `headroom` increments of objects of the entry heap; `OwnedBigCallRefinesAtPrims` is the claim
at `0 0`. -/
def OwnedBigCallRefinesFromAtPrims (headroom finalHeadroom : Nat)
    (primitives : Runtime.Primitives) (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (bigs : List FVarId) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls P)) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    CertiLean.Runtime.OwnedLocalsReady
        ((CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
          (declaration.params.toList.map (·.fvarId))).filter fun fvarId => !bigs.contains fvarId)
        [] entryState →
    entryState.DropsBig bigs →
    Exec (Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturnAt
      (fun _ allocation memory =>
        MpzTied (ghostOf entry entryHeap).headed entry allocation state memory)
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type) headroom finalHeadroom
      arguments state (Source.Model.leave state bodyState) result

/-- **A body that releases owned locals beside big numbers refines its claim from a headroom
(`OwnedBigCallRefinesFromAtPrims`), for all programs.** For a ghost `ghostOf entry entryHeap` with
the frame law at every entry world and entry heap (`framed`): if at every entry world and entry
heap the declaration has a generated callee whose function is `function` and whose body `code` is
`OwnedBigReady` at the closed calls of `P`, from the headroom `headroom` to `finalHeadroom` and at
the tie of the headed ghost, from the owned parameters outside `bigs` (`callees`), then its claim
from `headroom` to `finalHeadroom` holds. The call is `GeneratedCallee.ownedBigCallReturn`, with
the tie carried to the entry state (`MpzTied.of_preservesExistingBlocks`, and the binding of the
parameters keeps the heap). It holds for every program, module, declaration, list `bigs` and
pair of headrooms. -/
theorem ownedBigCallRefinesFromAtPrims_of {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    (checkedProgramInput : program.input = certified.program)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {function : Clight.Function}
    {bigs : List FVarId} {headroom finalHeadroom : Nat}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed),
          callee.declaration = declaration ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          callee.lowered.function = function ∧ callee.code = code ∧
          OwnedBigReady certified program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds (primitives.closeCalls P) callee.directContext declaration.type
            function finalHeadroom P functions (MpzTied (ghostOf entry entryHeap).headed entry)
            bigs headroom
            ((CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
              (declaration.params.toList.map (·.fvarId))).filter
                fun fvarId => !bigs.contains fvarId)
            [] code) :
    OwnedBigCallRefinesFromAtPrims headroom finalHeadroom primitives base ghostOf program
      projectionIds P function declaration bigs code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound owned big
    execution reserved allocation memory argumentValues relation counts valid tied related
    casted
  obtain ⟨callee, rfl, baseContext_eq, rfl, rfl, ready⟩ := callees entry entryHeap
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact callee.ownedBigCallReturn checkedProgramInput baseContext_eq (framed entry entryHeap)
    entry ready typed bound ⟨owned, big⟩ execution reserved allocation memory argumentValues
    relation counts valid
    (fun _ _ extension preserved => by
      obtain ⟨entryExtension, ties⟩ :=
        tied.of_preservesExistingBlocks (framed entry entryHeap).headed relation extension
          preserved
      exact ⟨entryExtension, boundHeap ▸ ties⟩)
    related casted

/-- **A body that releases owned locals beside big numbers refines its claim
(`OwnedBigCallRefinesAtPrims`), for all programs**: `ownedBigCallRefinesFromAtPrims_of` at the
headrooms `0` and `0`, from `OwnedBigReady` at the headroom `0` (`callees`). It holds for every
program, module, declaration and list `bigs`. -/
theorem ownedBigCallRefinesAtPrims_of {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    (checkedProgramInput : program.input = certified.program)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure} {code : Code .impure} {function : Clight.Function}
    {bigs : List FVarId}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed),
          callee.declaration = declaration ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          callee.lowered.function = function ∧ callee.code = code ∧
          OwnedBigReady certified program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds (primitives.closeCalls P) callee.directContext declaration.type
            function 0 P functions (MpzTied (ghostOf entry entryHeap).headed entry) bigs 0
            ((CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
              (declaration.params.toList.map (·.fvarId))).filter
                fun fvarId => !bigs.contains fvarId)
            [] code) :
    OwnedBigCallRefinesAtPrims primitives base ghostOf program projectionIds P function
      declaration bigs code :=
  ownedBigCallRefinesFromAtPrims_of (headroom := 0) (finalHeadroom := 0) framed checkedProgramInput
    callees

end CertiLean.CompCert.V318.Concrete.Runtime
