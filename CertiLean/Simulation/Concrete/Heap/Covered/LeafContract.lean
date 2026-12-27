/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.BigCases
public import CertiLean.Simulation.Concrete.Heap.Covered.LeafLet
public import CertiLean.Simulation.Concrete.Heap.Covered.LeafRun

/-!
# Covered runs after extern calls with big-number results

`CoveredContractReady` (`Simulation/Contract/CoveredContract.lean`) puts contract calls whose results
hold no heap reference in front of a covered run. This module puts in front of a covered run the
`let`s of modeled externs (`Source.Model.Prim`) whose results may be new big numbers, at the
covered fact with big-number leaves `LeafCovered`, for every program, function, frame, list of
owned locals and further entry premise `extra`:

* `CoveredLeafReady … P functions extra headroom owned code`: a body that begins with `let`s of
  standard externs whose calls are `Prim` steps that do not return their only argument and keep
  the state or allocate one big number, that name no declaration of `P` with a body, whose calls
  refine under the counts, `LeafCovered` and `extra`, and with projection `let`s of borrowed
  object locals, in any order, and goes on with a `CoveredRunReady` body.
* `CoveredLeafReady.withCall`: such a body at every call relation of closed calls of `P`.
* `CoveredLeafReady.leafRecursiveWith`: such a body has a counted simulation to every result
  relation under the entry premises `CountsReady headroom`, `LeafCovered` for the values of the
  owned locals and the frame, and `extra`, from that simulation of its covered runs. Each extern
  `let` is `LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering`, whose source side is
  `LeafCovered.primLet`; each projection `let` is
  `LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith`.
* `CoveredLeafReady.returnsAt`: the source run of such a body from `LeafCovered` returns at the
  covered fact with big-number leaves and the room of the counts at the final headroom (the call
  contract), from `CoveredRunReady.returnsAt` at `Payload.Leaf`.
* `CoveredLeafReady.leafCallReturnAbove`: every generated callee whose body is
  `CoveredLeafReady`, entered at `LeafCovered`, is a top-level counted call
  `CountedClightCallReturnAbove above extra`, for every `above` that passes to later worlds and
  larger sets of reserved blocks; rebased onto a caller frame
  (`CountedClightCallReturnAbove.callRun`) it is the run that
  `CoveredCallRunsKindAbove Payload.Leaf extra above` asks of each call. Its body simulation is
  `CoveredLeafReady.leafRecursiveWith`, whose covered runs are the induction
  `CoveredRunReady.leafRecursiveAboveAt` at the result relation
  `ResultRelationAt (WithCounts finalHeadroom extra)`, whose return step
  `LocatedEntryRelation.countedReturnRecursiveAt` keeps `extra`. A covered body is the case
  `CoveredLeafReady.covered`.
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
open CertiLean.Simulation.Concrete.Heap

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

/-- `CoveredLeafReady … returnType caller signatures frame finalHeadroom P functions extra headroom
owned code`: a body of the generated function `caller` that begins with `let`s of standard
externs with big-number results and projection `let`s, in any order, and goes on with a
`CoveredRunReady` body on the owned locals and the frame `frame`. -/
inductive CoveredLeafReady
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
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    Nat → List FVarId → Code .impure → Prop where
  /-- A covered run. -/
  | covered {headroom : Nat} {owned : List FVarId} {code : Code .impure}
      (ready :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned code) :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned code
  /-- `let y := f xs; next` of a standard extern `f` on the locals `ids`, not a self tail call,
  with the parameter types of every declaration of `P` named `f`, whose calls are `Prim` steps
  that do not return their only argument (`prim`), keep the state with a result that names no
  heap address or allocate one big number (`grows`), return a scalar only into a local of no
  object type (`resultBoxed`), return values of the `let`'s type at the
  result types of `P` (`resultTyped`), name no declaration of `P` with a body (`noBody`) and
  refine under the counts at a positive `headroom`, `LeafCovered` and `extra` when the count 1 has
  room for `headroom` (`calls`), of a
  local `y` that is not owned: `y` is an owned local of `next`. -/
  | primLet {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {ids : List FVarId}
      (call : ExternCallLet program directContext caller functions declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (arguments_eq : call.arguments.toList = ids.map fun id => .fvar id)
      (parameterTypes :
        ∀ d ∈ P, d.name = call.name →
          CallParameterTypes directContext call.arguments.toList d.params.toList)
      (resultTyped :
        ∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            ModuleResultTyped P call.name result → GeneratedValueType result declaration.type)
      (prim :
        ∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          primitives.call call.name values state finalState result →
            CertiLean.Source.Model.Prim call.name values state finalState result ∧
              ¬ (finalState = state ∧ values = [result]))
      (grows :
        ∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          primitives.call call.name values state finalState result →
            (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (finalState, result) =
                state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n))
      (resultBoxed :
        ∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (scalar : CertiLean.Runtime.Scalar),
          primitives.call call.name values state finalState (.scalar scalar) →
            ScalarLocal directContext declaration.fvarId)
      (positive : 0 < headroom)
      (noBody : ∀ d ∈ P, d.name = call.name → ∀ body, d.value ≠ .code body)
      (calls :
        1 + headroom < 2 ^ 31 → ∀ arguments state finalState result,
          typedCalls P primitives.call call.name arguments state finalState result →
            ModuleCallRunAt (WithCounts headroom fun allocation state memory =>
                CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state ∧
                  extra allocation state memory)
              program runtime projectionIds P functions call.name arguments state finalState
              result)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredLeafReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom
          (declaration.fvarId :: owned) next) :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.let declaration next)
  /-- A projection `let y := x.i; next` with an object result type, at the projection identifiers
  of the generated-main inline header, an emitted program with the generated-main composites, the
  emitted function names of `caller` (`functionNames`) and the Nat literal target compatibility
  of the context (`compatibility`), of a local `y` that no owned local names: `y` is borrowed,
  and `next` goes on with the same owned locals. -/
  | projection {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (functionNames :
        OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
          (model := clightModel program runtime)
          (clightContext := LP64ClightContext.context)
          directContext caller)
      (compatibility :
        RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredLeafReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom owned
          next) :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.let declaration next)

/-- `CoveredLeafReady` at a call relation `R` of closed calls of `P` over `primitives.call`
(`sub`): a closed call is a call of `primitives.call` or of a declaration of `P` with a body
(`Source.closedCall_cases`), and an extern `let` names no declaration of `P` with a body
(`noBody`), so its calls under `R` are calls of `primitives.call`; a projection `let` makes no
call; a covered run is `CoveredRunReady.withCall`. -/
theorem CoveredLeafReady.withCall
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {owned : List FVarId} {code : Code .impure}
    (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    {enter : CertiLean.Runtime.State → CertiLean.Runtime.State}
    {leave : CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.State}
    (sub :
      ∀ name values state finalState result, R name values state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call enter leave name
          values state finalState result)
    (ready :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned code) :
    CoveredLeafReady certified program runtime projectionIds { primitives with call := R }
      directContext returnType caller signatures frame finalHeadroom P functions extra headroom
      owned code := by
  induction ready with
  | covered ready => exact .covered (ready.withCall R)
  | primLet call notTail arguments_eq parameterTypes resultTyped prim grows resultBoxed positive
      noBody calls fresh _ ih =>
      have extern : ∀ {values state finalState result},
          R call.name values state finalState result →
            primitives.call call.name values state finalState result := fun called =>
        (Source.closedCall_cases (sub _ _ _ _ _ called)).resolve_right
          fun ⟨d, member, named, body, value, _⟩ => noBody d member named body value
      exact .primLet call notTail arguments_eq parameterTypes
        (fun _ _ _ _ called => resultTyped _ _ _ _ (extern called))
        (fun _ _ _ _ called => prim _ _ _ _ (extern called))
        (fun _ _ _ _ called => grows _ _ _ _ (extern called))
        (fun _ _ _ _ called => resultBoxed _ _ _ _ (extern called))
        positive noBody (fun room _ _ _ _ typed => calls room _ _ _ _ ⟨typed.1, extern typed.2⟩)
        fresh ih
  | projection projectionIds_eq certificate composites_eq functionNames compatibility valueShape
      objectType fresh _ ih =>
      exact .projection projectionIds_eq certificate composites_eq functionNames compatibility
        valueShape objectType fresh ih

/-- **Soundness of `CoveredLeafReady`.** Every `CoveredLeafReady` body `code` on the owned locals
`owned` at `headroom`, for every program of `certified`, has a simulation to every result relation
`resultRelation` under the entry premises `CountsReady headroom`, `LeafCovered` for the values of
`owned` and the frame, and `extra`, when every covered run has that simulation (`covered`, which
`CoveredRunReady.leafRecursiveAboveAt` gives), `above` holds at every world and memory reached
from the root with the locals added to the reserved blocks (`aboveAt`), and `extra` survives
target-only activity (`keepsPreserve`) and the write of a local (`keeps`). The node rule of an
extern `let` is `LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering` at the headroom
`headroom` before and after the call: the extern's call is a counted run by `calls` from every
caller world with the counts, `LeafCovered` and `extra`, and the state after the `let` is
`LeafCovered` with `y` owned by `LeafCovered.primLet`. The node rule of a projection `let` is
`LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith`, with `extra` carried over the call
of `lean_ctor_get` by `keeps.preserve` and over the write of `y` by `keeps.write`. -/
theorem CoveredLeafReady.leafRecursiveWith
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    (covered :
      ∀ {headroom : Nat} {owned : List FVarId} {code : Code .impure},
        CoveredRunReady certified program runtime projectionIds primitives directContext
            returnType lowered.function signatures frame finalHeadroom headroom owned code →
          1 + headroom < 2 ^ 31 →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives projectionIds directContext lowered functionContinuation
            executionContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation code [] root
            (entryPremises :=
              [CountsReady headroom, fun _ sourceState _ =>
                CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
                  sourceState, extra]))
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom P functions extra headroom
        owned code)
    (bounded : 1 + headroom < 2 ^ 31) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) := by
  induction ready with
  | covered ready => exact covered ready bounded
  | @primLet owned declaration _ _ call notTail arguments_eq parameterTypes resultTyped prim _ _
      positive _ calls fresh _ nextRecursive =>
      exact LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
        (fact := fun sourceState =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame) sourceState)
        (nextFact := fun sourceState =>
          CertiLean.Runtime.LeafCovered
            ((declaration.fvarId :: owned).filterMap sourceState.read ++ frame) sourceState)
        keepsPreserve
        (fun _ _ _ _ _ _ _ outcome kept =>
          keeps.write kept outcome.finalRelation outcome.destinationLookup outcome.assignment)
        aboveAt call.toCallLetTarget notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
          (by
            intro argument member erased
            rw [arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        (by
          intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
            argumentsLowering fresh
          obtain rfl : surfaceArguments = call.surfaceArguments :=
            Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
          exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨reads, run⟩ :=
            calls bounded values sourceState evaluatedState result
              (CallParameterTypes.typedCall (calls := primitives.call) parameterTypes
                sourceTyped evaluation called)
              call.function call.functionLookup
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
            resultTyped _ _ _ _ called typed⟩)
        (fun holds fits evaluation =>
          CertiLean.Runtime.LeafCovered.primLet call.value_eq
            (fun _ _ _ _ step => .inl (prim _ _ _ _ step)) positive fresh holds fits evaluation)
        nextRecursive
  | projection projectionIds_eq certificate composites_eq functionNames compatibility valueShape
      objectType fresh _ nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredLeafProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType fresh
        (fun located outcome preservation holds =>
          keeps.write
            (keeps.preserve holds located.entry.invariant.state.runtime
              outcome.allocationExtension preservation)
            outcome.finalRelation outcome.destinationLookup outcome.assignment)
        nextRecursive

/-- **The source run of a `CoveredLeafReady` body keeps the covered fact with big-number leaves,
for every program.** Under the call contract `contract` at `State.KindHeap Payload.Leaf`, a run of
a `CoveredLeafReady` body from `LeafCovered` for the values of `owned` and the frame, with no
unboxed scalar in an owned local of object type (`boxed`) and room for increments by `headroom`
in the counts (`fits`, `bounded`), returns `result` at `Entry` for `result :: frame`, with
present children, a heap of `Payload.Leaf` objects, room for `finalHeadroom`, and no unboxed
scalar result at an object return type. A covered run is `CoveredRunReady.returnsAt` at
`Payload.Leaf`; an extern `let` is `LeafCovered.primLet`, with the locals and the room of the
counts kept by `grows` (`State.read_of_natGrow`, `CountsFit.natGrow`) and the new local boxed by
`resultBoxed`; a projection `let` writes a borrowed local that no owned local names
(`OwnedLocalsCovered.write`, `ChildrenPresent.write`, `State.KindHeap.write`). -/
theorem CoveredLeafReady.returnsAt
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {owned : List FVarId} {code : Code .impure} {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (contract :
      CertiLean.Runtime.CallContractWith
        (CertiLean.Runtime.State.KindHeap CertiLean.Runtime.Payload.Leaf)
        (signatureFlagsCosts signatures) (signatureObjects signatures) primitives.call)
    (ready :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned code)
    (fact : CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state)
    (boxed : ObjectLocalsBoxed directContext owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.KindHeap CertiLean.Runtime.Payload.Leaf ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true → ∀ scalar, result ≠ .scalar scalar) := by
  induction ready generalizing state with
  | covered ready =>
      exact ready.returnsAt (closures := false) (bigs := true) (fun _ _ _ => .inl ⟨_, _, _, rfl⟩)
        (fun _ payload => payload.elim .inl fun big => .inr (.inr (.inl ⟨rfl, big⟩))) contract
        fact boxed fits bounded execution
  | @primLet owned declaration _ _ call _ _ _ _ prim grows resultBoxed positive _ _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have shaped := evaluation
      rw [call.value_eq] at shaped
      obtain ⟨values, -, called⟩ := Source.evalLet_fap_inv shaped
      have grown := grows _ _ _ _ called
      exact ih
        (CertiLean.Runtime.LeafCovered.primLet call.value_eq
          (fun _ _ _ _ step => .inl (prim _ _ _ _ step)) positive fresh fact fits evaluation)
        ((boxed.of_read (CertiLean.Runtime.State.read_of_natGrow grown)).write
          fun isScalar lookup => resultBoxed _ _ _ _ (isScalar ▸ called) _ lookup)
        ((fits.natGrow bounded grown).write _ _) nextExecution
  | projection _ _ _ _ _ valueShape _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, _, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      cases projection
      exact ih
        ⟨CertiLean.Runtime.OwnedLocalsCovered.write (frame := frame) fact.1 fresh,
          fact.2.1.write _ _,
          CertiLean.Runtime.State.KindHeap.write (kind := CertiLean.Runtime.Payload.Leaf)
            fact.2.2 _ _⟩
        (boxed.write_fresh fresh) (fits.write _ _) nextExecution

/-- **The top-level counted call of a callee with extern `let`s and big-number leaves, from the
caller worlds of `above`.** For every program of `certified`, every premise `above` of caller worlds
that passes to later worlds and to larger sets of reserved blocks (`transport`, `mono`), every
premise `extra` that ties each entry to the headed ghost `ghost.headed` (`ties`), that the steps
keep (`keeps`, `keepsIncrement`, `keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`,
`keepsStore`, `keepsPreserve`) and that reads the source state only through its heap
(`keeps.heap`), and every generated callee whose body is `CoveredLeafReady` from `headroom` to
`finalHeadroom`, with calls of the signatures that are
`CoveredCallRunsKindAbove Payload.Leaf extra above`, when the count
1 has room for `headroom` (`bounded`): a call whose parameters bind to typed `arguments` at
`LeafCovered` for the values of `owned` and the frame, and whose body runs to `result`, is a
top-level counted call from every caller world with `above`, the counts and `extra`, returning to
`stop` with the counts at `finalHeadroom` and `extra` (`CountedClightCallReturnAbove above extra`),
from the arguments that the C function takes. It is
`CountedClightCallReturnAbove.of_countedRecursiveAt` at `CoveredLeafReady.leafRecursiveWith`, whose
covered runs are `CoveredRunReady.leafRecursiveAboveAt` at the result relation `ResultRelationAt
(WithCounts finalHeadroom extra)` with the return step
`LocatedEntryRelation.countedReturnRecursiveAt`; its premise `aboveAt` holds since `above` holds at
the caller world and passes to the root and later worlds of the callee. -/
theorem CoveredLeafReady.leafCallReturnAbove
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport above) (mono : WarmMono above)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost}
    (runs :
      CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
        projectionIds primitives signatures)
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (ready :
      CoveredLeafReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom P functions
        extra headroom owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact :
      CertiLean.Runtime.LeafCovered (owned.filterMap entryState.read ++ frame) entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturnAbove above extra program runtime projectionIds callee.lowered.function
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
  exact CountedClightCallReturnAbove.of_countedRecursiveAt callee
    (fun _ _ _ holds entryLocals _ rootAllocation extension =>
      CoveredLeafReady.leafRecursiveWith (root := none)
        (fun extends_ preserves =>
          mono (fun _ => Or.inr)
            (transport _ _ _ _ _
              (transport _ _ _ _ _ holds extension
                (Memory.State.PreservesReservedBlocks.refl _ _))
              extends_ preserves))
        keeps keepsPreserve
        (fun ready bounded =>
          CoveredRunReady.leafRecursiveAboveAt (root := none)
            (returnRelation := fun continuation =>
              ResultRelationAt (WithCounts finalHeadroom extra) program runtime primitives
                projectionIds continuation entryLocals rootAllocation)
            checkedProgramInput directTarget callee.functionNames
            (programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl) runs
            (fun extends_ preserves =>
              mono (fun _ => Or.inr)
                (transport _ _ _ _ _
                  (transport _ _ _ _ _ holds extension
                    (Memory.State.PreservesReservedBlocks.refl _ _))
                  extends_ preserves))
            ties keeps keepsIncrement keepsDecrement keepsRelease keepsErase keepsFree keepsStore
            keepsPreserve
            (fun fvarId ready le _ =>
              LocatedEntryRelation.countedReturnRecursiveAt keeps fvarId ready le)
            ready bounded)
        ready bounded)
    keepsPreserve keeps.heap bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    entryFact execution

end CertiLean.CompCert.V318.Concrete.Runtime
