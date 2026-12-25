/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.Application
import CertiLean.Simulation.Concrete.Data.ScalarProjLet
import CertiLean.Simulation.Concrete.Heap.Call.Let

/-!
# The counted closure-application let

The emitter turns `let x := f y₁ … yₙ` with `n ≤ closureMaxArgs` into `x = lean_apply_n(f, y₁, …,
yₙ);`, whose lowering runs the setup of the arguments, calls the header's `lean_apply_n` into a
fresh temporary and stores the temporary into the destination local
(`closureApplicationClightStatement` is the statement at the empty setup). The counted
simulations `CountedLocatedRecursiveWith` (`Heap/Counted.lean`) relate only the constructor
objects of the heap (`AllocationStateRelation`); the C rules of `lean_apply_n` read the closure
block, so this module adds the closure blocks to the entry premises:

* `ClosureCountedRecursiveWith … code headroom fact extra body`: `CountedLocatedRecursiveWith …
  headroom fact body` with the further entry premise that the closure objects of the source heap
  are related to their blocks by `code` (`EmbeddedClosureHeapRelation`) and, after it, the entry
  premises `extra`; `LocatedRecursiveWith.append_entryPremises` adds entry premises at the end;
* `ClosureCountedRecursive … code headroom fact body`: its case at `extra := []`;
* `CountedLocatedRecursiveWith.closureCountedRecursive`: every counted simulation is one;
* `LocatedRecursiveWith.of_entryPremises_imp`: a located simulation under some entry premises is
  one under every list of entry premises that gives them;
* `LocatedEntryRelation.ClosureCountedRecursive.strengthen`: a closure simulation at a fact is one
  at every stronger fact;
* `LocatedEntryRelation.ClosureCountedRecursive.strengthenFits`: the same at every fact that gives
  it together with the room of the counts at the headroom, which `CountsReady` gives;
* `closureApplicationLowering`: the emission of `let x := f y₁ … yₙ` and its lowering to the setup
  of the arguments, the call of `lean_apply_n` into a fresh temporary and the store of the
  temporary, for every `n ≤ closureMaxArgs` and every function and arguments of object-pointer
  types;
* `LocatedEntryRelation.countedClosureApplicationLetRecursive`: a simulation of the continuation
  extends to `let x := f y₁ … yₙ` when every source application of the model refines the external
  call of `lean_apply_n` (`CountedApplicationsRefine`);
* `ClosureCountedRecursiveWith.closureApplicationLet`: the same step at further entry premises
  `extra`, from the application contract at `extra` (`CountedApplicationsRefineWith`, which also
  keeps every member of `extra` across the call), for every `extra` whose members survive
  target-only activity that preserves every existing block and the assignment of a local block
  (`KeepsLetAssign`); `countedClosureApplicationLetRecursive` is its case at `extra := []`;
* `CountedClightCallRunAboveTo.of_closureCountedRecursive`: the call of a generated function whose
  body has a `ClosureCountedRecursive` simulation runs from the callers whose memory holds the
  closure blocks of the source heap, to the counts after the return (`CountedClightCallRunAboveTo`
  of `Heap/CallLet.lean`, the callee run of `countedCallLetRecursiveWith_of_lowering` at those
  closure blocks); `ClosureCountedCallRun.of_closureCountedRecursive` is it without the counts
  after the return (`ClosureCountedCallRun.of_aboveTo`, for every such run);
* `CountedClightCallRunAboveTo.of_closureCountedRecursiveWith`: the same call for a body with a
  `ClosureCountedRecursiveWith` simulation at further entry premises `extra`, from the callers
  whose memory also satisfies every member of `extra`, for every `extra` whose members survive
  target-only activity that preserves every existing block and read the source state only
  through its heap; `of_closureCountedRecursive` is its case at `extra := []`;
* `CountedClightCallRunAboveTo.of_closureCountedRecursiveOn`: the same call at every result
  relation of the body whose returns to `stop` give the counts and a caller relation `after` in the
  final world, to `after` after the return; `of_closureCountedRecursiveWith` is its case at the
  counted result relation and `after := True`.

The counts and the closure blocks cross the argument setup, which keeps every existing block, by
`CountsReady.preserveTarget` and `EmbeddedClosureHeapRelation.transport`; the call by
`CountedApplicationsRefine`, used with the caller's locals and the `reserved` blocks; and the store
of the result into the destination local, whose block is the image of no heap address, by
`LetCallOutcome.countsReady_of_callMemory` and `EmbeddedClosureHeapRelation.ofAgreesAt`. All
results are operational refinement statements (compiler IR → C refinement).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
`ClosureCountedRecursiveWith … code headroom fact extra body` is the located simulation of `body`
whose entry premises are `CountsReady headroom`, `fact` of the source state, the closure objects
of the source heap related to their blocks by `code` (`EmbeddedClosureHeapRelation`) and, after
them, every member of `extra` of the world, the source state and the target memory. Further
premises at the end weaken it (`LocatedRecursiveWith.append_entryPremises`, at `extra ++ more`).
-/
def ClosureCountedRecursiveWith
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (code : Name → Value)
    (headroom : Nat)
    (fact : Runtime.State → Prop)
    (extra : List (BlockAllocation → Runtime.State → Memory.State → Prop))
    (body : Code .impure) : Prop :=
  LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
    projectionIds directContext lowered functionContinuation executionContinuation targetLocals
    rootAllocation sourceJoins sourceResult resultRelation body
    (entryPremises :=
      CountsReady headroom :: (fun _ sourceState _ => fact sourceState) ::
        (fun allocation sourceState targetMemory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory) ::
          extra)

/--
`ClosureCountedRecursive … code headroom fact body` is `ClosureCountedRecursiveWith … code headroom
fact [] body`: `CountedLocatedRecursiveWith … headroom fact body` with the further entry premise
`EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory`: every closure
object of the entry heap is related by `code` to the block its address maps to.
-/
def ClosureCountedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (code : Name → Value)
    (headroom : Nat)
    (fact : Runtime.State → Prop)
    (body : Code .impure) : Prop :=
  ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
    sourceJoins sourceResult resultRelation code headroom fact [] body

/-- **Stronger entry premises.** A located simulation under the entry premises `entryPremises`
is one under the entry premises `stronger` when, on every world, source state and target memory,
the members of `stronger` together give every member of `entryPremises` (`implies`). -/
theorem LocatedRecursiveWith.of_entryPremises_imp
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {entryPremises stronger : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (implies :
      ∀ allocation sourceState targetMemory,
        (∀ premise ∈ stronger, premise allocation sourceState targetMemory) →
          ∀ premise ∈ entryPremises, premise allocation sourceState targetMemory)
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root stronger := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact fun located =>
      withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp (recursive located) (implies _ _ _ held)
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
        (implies _ _ _ held)

namespace LocatedEntryRelation

variable {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
  {resultRelation :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
  {code : Name → Value} {headroom : Nat} {fact stronger : Runtime.State → Prop}
  {body : Code .impure}

/-- A closure simulation at a fact is one at every fact that gives it together with the room of
the counts at its headroom: the fact is an entry premise, and the entry premise
`CountsReady headroom` gives that room (`CountsFit.of_countsReady`). -/
theorem ClosureCountedRecursive.strengthenFits
    (simulation :
      ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom fact body)
    (implies : ∀ state, stronger state → CountsFit headroom state → fact state) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom stronger body := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    closures sourceTyped rootExtension rootFrame execution
  exact simulation reservedValid rootAvoids rootBelow localsUnreserved located counts
    (implies _ holds (CountsFit.of_countsReady counts)) closures sourceTyped rootExtension rootFrame
    execution

/-- A closure simulation at a fact is one at every stronger fact: the fact is an entry premise. -/
theorem ClosureCountedRecursive.strengthen
    (simulation :
      ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom fact body)
    (implies : ∀ state, stronger state → fact state) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom stronger body :=
  strengthenFits simulation fun state holds _ => implies state holds

end LocatedEntryRelation

/-- Every counted simulation is a `ClosureCountedRecursive` simulation at every `code`: the
further entry premise weakens it (`withEntryPremises_append`). -/
theorem CountedLocatedRecursiveWith.closureCountedRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {body : Code .impure}
    (simulation :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact body)
    (code : Name → Value) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact body := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  exact withEntryPremises_append [_]
    (simulation reservedValid rootAvoids rootBelow localsUnreserved located)

/-- The Surface-C expressions emitted for the arguments of a `CallArgumentTypes` list, with their
array types decayed (the parameter types of `Direct.runtimeCall`), have the Clight types of the
list. -/
theorem CallArgumentTypes.ofTypes_emitted {directContext : Direct.Context}
    {arguments : List (Arg .impure)} {types : List Clight.CType}
    (argumentTypes : CallArgumentTypes directContext arguments types) :
    ∀ {surfaceArguments : List Surface.Expr},
      arguments.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
      ToClight.ofTypes LP64ClightContext.context
          (surfaceArguments.map fun argument => argument.typeOf.decayArgument) =
        .ok types := by
  induction argumentTypes with
  | nil =>
      intro surfaceArguments emission
      cases emission
      simp [ToClight.ofTypes, Pure.pure, Except.pure]
  | @cons fvarId sourceType surfaceType type arguments types typeLookup surfaceEmission
      typeTranslation tail ih =>
      intro surfaceArguments emission
      cases name : directContext.localName fvarId with
      | none =>
          simp [Direct.emitArg, Direct.Context.local, name, Bind.bind, Except.bind] at emission
      | some name' =>
          cases rest : arguments.mapM (Direct.emitArg directContext) with
          | error error =>
              simp [Direct.emitArg, Direct.Context.local, name, typeLookup, surfaceEmission,
                rest, Bind.bind, Except.bind, Pure.pure, Except.pure] at emission
          | ok restArguments =>
              simp [Direct.emitArg, Direct.Context.local, name, typeLookup, surfaceEmission,
                rest, Bind.bind, Except.bind, Pure.pure, Except.pure] at emission
              subst emission
              have decay : surfaceType.decayArgument = surfaceType := by
                rcases Direct.ofImpureType_result_cases surfaceEmission with
                    h | h | h | h | h | h | h | h <;> subst h <;> rfl
              simp [ToClight.ofTypes, Surface.Expr.typeOf, decay, typeTranslation, ih rest,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
  | @erased arguments types tail ih =>
      intro surfaceArguments emission
      cases literal : Direct.natLiteral directContext 0 with
      | error error =>
          simp [Direct.emitArg, Direct.zeroObject, literal, Bind.bind, Except.bind] at emission
      | ok literalExpression =>
          cases rest : arguments.mapM (Direct.emitArg directContext) with
          | error error =>
              simp [Direct.emitArg, Direct.zeroObject, literal, rest, Bind.bind, Except.bind,
                Pure.pure, Except.pure] at emission
          | ok restArguments =>
              simp [Direct.emitArg, Direct.zeroObject, literal, rest, Bind.bind, Except.bind,
                Pure.pure, Except.pure] at emission
              subst emission
              have decay :
                  (Direct.boxCall literalExpression).typeOf.decayArgument =
                    .leanObjectPointer := rfl
              rw [List.map_cons, ToClight.ofTypes, decay,
                RuntimeHeaderClight.ofType_leanObjectPointer, ih rest]
              rfl

/--
**The lowering of a closure-application `let`.** For `let x := f y₁ … yₙ` (`declaration.value =
.fvar closure arguments`, `n = arity.value ≤ directContext.closureMaxArgs`) of an object type whose
function and arguments have object-pointer Clight types (`argumentTypes`), the emission is the
single assignment `x = lean_apply_n(f, y₁, …, yₙ);`, and for emitted arguments that lower with the
setup `setup` it lowers to the setup, the call of the header's `lean_apply_n` (`header`) into the
fresh temporary of `fresh`, and the store of the temporary into the destination local.
-/
theorem closureApplicationLowering
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    {declaration : LetDecl .impure}
    {closure : FVarId}
    {arguments : Array (Arg .impure)}
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (bounded : arguments.size ≤ directContext.closureMaxArgs)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (argumentTypes :
      CallArgumentTypes directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    {loweringState argumentState : ToClight.State}
    (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
    {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
    {clightArguments : List Clight.Expr}
    (emission :
      (Arg.fvar closure :: arguments.toList).mapM (Direct.emitArg directContext) =
        .ok surfaceArguments)
    (lowering :
      (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
        .ok ((setup, clightArguments), argumentState))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :
    ∃ surfaceStatement,
      Direct.emitLet directContext declaration = .ok [surfaceStatement] ∧
        (ToClight.lowerStatement LP64ClightContext.context surfaceStatement).run loweringState =
          .ok
            (.sequence
              (.sequence (Clight.Statement.makeSeq setup)
                (.call (some fresh.identifier)
                  (.variable header.identifier
                    (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context
                      arity))
                  clightArguments))
              (.assign (ToClight.localExpr destination.generatedLocal.binding)
                (.tempVariable fresh.identifier
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))),
              fresh.finalState) := by
  have surface_eq : destination.destinationSurfaceType = .leanObjectPointer :=
    Except.ok.inj (destination.typeEmission.symm.trans objectType)
  have functionType :
      ToClight.ofType LP64ClightContext.context
          (.function .leanObjectPointer
            (surfaceArguments.map fun argument => argument.typeOf.decayArgument)) =
        .ok (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context arity) := by
    rw [ToClight.ofType, argumentTypes.ofTypes_emitted emission,
      RuntimeHeaderClight.ofType_leanObjectPointer]
    rfl
  cases functionEmission : directContext.local closure with
  | error error =>
      simp [Direct.emitArg, functionEmission, Bind.bind, Except.bind] at emission
  | ok function =>
  cases rest : arguments.toList.mapM (Direct.emitArg directContext) with
  | error error =>
      simp [Direct.emitArg, functionEmission, rest, Bind.bind, Except.bind] at emission
  | ok restArguments =>
  have surfaceArguments_eq : surfaceArguments = function :: restArguments := by
    simp [Direct.emitArg, functionEmission, rest, Bind.bind, Except.bind, Pure.pure,
      Except.pure] at emission
    exact emission.symm
  subst surfaceArguments_eq
  refine ⟨.assign (.local (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType)
    (Direct.runtimeCall ("lean_apply_" ++ toString arguments.size) .leanObjectPointer
      (function :: restArguments)), ?_, ?_⟩
  · have nonempty : arguments.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro isEmpty
      have positive := arity.positive
      have empty := Array.isEmpty_iff_size_eq_zero.mp isEmpty
      omega
    have notMany : ¬ arguments.size > directContext.closureMaxArgs := by omega
    unfold Direct.emitLet
    rw [destination.typeEmission]
    simp only [value_eq]
    simp [Direct.emitClosureApplication, nonempty, functionEmission, Direct.emitArgs, rest,
      objectType, notMany, Direct.assignment, surface_eq, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
  · have leftLowering :=
      SemanticBridge.lower_local_lvalue LP64ClightContext.context loweringState
        destination.generatedLocal.binding (Direct.binderName declaration.binderName)
        destination.destinationSurfaceType destination.generatedLocal.resolves
        destination.generatedLocal.kind
    have name_eq :
        LP64ClightContext.context.identifier ("lean_apply_" ++ toString arguments.size) =
          some header.identifier := by
      rw [size_eq]
      exact header.identifier_eq
    have functionLowering :=
      ToClight.lower_global_expression LP64ClightContext.context loweringState
        ("lean_apply_" ++ toString arguments.size) _ header.identifier _ name_eq functionType
    have decay :
        ToClight.decayArray
            (.variable header.identifier
              (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context
                arity)) =
          .variable header.identifier
            (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context arity) := by
      simp [ToClight.decayArray, Clight.Expr.typeOf,
        ClosureApplicationHeaderClight.fixedFunctionType]
    rw [decay] at functionLowering
    have assignmentLowering :=
      lowerStatement_assign_call_of_argumentSetup (surfaceResult := .leanObjectPointer)
        (by intro isVoid; cases isVoid) leftLowering functionLowering lowering
        (RuntimeHeaderClight.ofType_leanObjectPointer _) fresh.lower
    simpa [Direct.runtimeCall, Direct.runtimeFunction, ToClight.assignLValue] using
      assignmentLowering

/--
**The closure-application `let` in the located simulations, before every Clight tail and at every
lexical root.**

For a `let x := f y₁ … yₙ` (`declaration.value = .fvar closure arguments`, `n = arity.value`) of
an object type in the generated function `lowered.function`, every simulation of the continuation
`next` whose entry premises are `CountsReady headroom`, `nextFact`, the closure blocks at `code`
(`EmbeddedClosureHeapRelation`) and `extra` extends to the `let` at the same premises with `fact` in
place of `nextFact`, at every result relation, Clight tail, lexical root and return type of the root
frame, under the premises of `LocatedEntryRelation.countedClosureApplicationLetRecursive` with the
application contract at `extra` and `within` (`applications`, `CountedApplicationsRefineWith`), when
every member of `extra` survives target-only activity that preserves every existing block
(`preserves`, for the argument setup) and the assignment of a local block (`letAssigns`,
`KeepsLetAssign`, for the store of the result), and every member of `within` holds at every world
that extends the root world and every memory that preserves the reserved blocks of the root frame
(`rooted`). The members of `extra` cross the setup by `preserves`, the call by `applications`, and
the store into the destination local by `letAssigns` at a call that changes nothing. Those of
`within`, for example the once cells that the called functions read, hold before every call of the
body, so they are no premises of the simulations.
-/
theorem LocatedRecursiveWith.closureApplicationLet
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {runtimeHeader : Program.HeaderBoundary}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {closure : FVarId}
    {arguments : Array (Arg .impure)}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra within : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        ClosureApplicationExecution.FixedResolvedTarget (clightModel program runtime) targetLocals
          temps memory LP64ClightContext.context arity header)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (bounded : arguments.size ≤ directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (applications :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure headroom
        (extra ++ within))
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (rooted :
      ∀ premise ∈ within, ∀ ⦃allocation : BlockAllocation⦄ ⦃state : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation →
          rootMemory.PreservesReservedBlocks reserved memory → premise allocation state memory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises :=
          CountsReady headroom :: (fun _ sourceState _ => nextFact sourceState) ::
            (fun allocation sourceState targetMemory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap
                targetMemory) ::
              extra)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      clightTail root
      (entryPremises :=
        CountsReady headroom :: (fun _ sourceState _ => fact sourceState) ::
          (fun allocation sourceState targetMemory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory) ::
            extra) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  have counts : CountsReady headroom allocation sourceState targetMemory :=
    held _ (List.mem_cons.mpr (.inl rfl))
  have holds : fact sourceState :=
    held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  have closures :
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory :=
    held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))))
  have extraHeld : ∀ premise ∈ extra, premise allocation sourceState targetMemory :=
    fun premise member =>
      held premise
        (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr member))))))
  intro sourceTyped rootExtension rootFrame sourceExecution
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  -- The source application.
  have applicationStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.fvar closure arguments) evaluatedState value := by
    simpa only [value_eq] using valueStep
  obtain ⟨closureSource, values, closureRead, sourceArguments, applied⟩ :
      ∃ closureSource values,
        (Runtime.model primitives).read sourceState closure = some closureSource ∧
          EvalArgs (Runtime.model primitives) sourceState arguments.toList values ∧
          primitives.applyClosure closureSource values sourceState evaluatedState value := by
    have invert :
        ∀ {model : RuntimeModel} {state finalState : model.State} {type : Lean.Expr}
          {fvarId : FVarId} {arguments : Array (Arg .impure)} {result : model.Value},
          EvalLet model state type (.fvar fvarId arguments) finalState result →
            ∃ closureSource values, model.read state fvarId = some closureSource ∧
              EvalArgs model state arguments.toList values ∧
              model.applyClosure closureSource values state finalState result := by
      intro model state finalState type fvarId arguments result evaluation
      cases evaluation with
      | closureApply read arguments applying => exact ⟨_, _, read, arguments, applying⟩
    exact invert applicationStep
  have allArguments :
      EvalArgs (Runtime.model primitives) sourceState (.fvar closure :: arguments.toList)
        (closureSource :: values) :=
    .cons (.fvar closureRead) sourceArguments
  obtain ⟨keepsReads, run⟩ :=
    applications closureSource values sourceState evaluatedState value applied
  have arity_eq : arity.value = values.length := by
    rw [sourceArguments.length_eq, Array.length_toList, size_eq]
  -- The argument setup.
  rcases located.entry.invariant.lexicalEntry with ⟨lexicalEntry⟩
  have argumentsReady :
      Every (ArgReady lexicalEntry.scope) (.fvar closure :: arguments.toList) := by
    have letReady := CertiLean.CodeReady.letDecl_value lexicalEntry.ready
    rw [value_eq] at letReady
    exact ⟨letReady.1, letReady.2.2.2⟩
  obtain ⟨setup⟩ :=
    argumentsSetup sourceTyped allArguments located.entry.invariant.state
      (lexicalEntry.capturedReads.argReads allArguments argumentsReady)
  obtain ⟨destinationBlock, destinationLookup⟩ := located.letTargetLookup destination
  have destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context := by
    have translation :
        ToClight.ofType LP64ClightContext.context Surface.CType.leanObjectPointer =
          .ok destination.generatedLocal.binding.type :=
      (congrArg (ToClight.ofType LP64ClightContext.context)
        (Except.ok.inj (destination.typeEmission.symm.trans objectType))).symm.trans
        destination.generatedLocal.typeTranslation
    exact Except.ok.inj
      (translation.symm.trans (RuntimeHeaderClight.ofType_leanObjectPointer _))
  have byValue :=
    generatedLocal_byValue_of_impureType destination.generatedLocal destination.typeEmission
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate setup.finalState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  obtain ⟨_, prefixEmission, statementLowering⟩ :=
    closureApplicationLowering header value_eq size_eq bounded objectType argumentTypes destination
      setup.emission setup.lowering fresh
  obtain ⟨_, childStatements, _, childEmission, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  let childClight : List Clight.Statement :=
    match (ToClight.lowerStatements LP64ClightContext.context childStatements).run
        fresh.finalState with
    | .ok (statements, _) => statements
    | .error _ => []
  have setupFrame : rootMemory.PreservesReservedBlocks reserved setup.finalMemory :=
    rootFrame.trans
      (setup.preservation.preservesReservedBlocks fun block isReserved =>
        rootFrame.validBlock (reservedValid block isReserved))
  have setupAvoids : setup.laterAllocation.embedding.Avoids reserved :=
    (rootExtension.trans setup.allocationExtension).avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  have setupCounts : CountsReady headroom setup.laterAllocation sourceState setup.finalMemory :=
    counts.preserveTarget located.entry.invariant.state.runtime setup.allocationExtension
      setup.preservation
  have setupClosures :
      EmbeddedClosureHeapRelation setup.laterAllocation.embedding code sourceState.heap
        setup.finalMemory :=
    closures.transport
      (fun _ _ lookup => located.entry.invariant.state.runtime.heapAddressBelow lookup)
      setup.allocationExtension setup.preservation
  have setupExtra :
      ∀ premise ∈ extra, premise setup.laterAllocation sourceState setup.finalMemory :=
    fun premise member =>
      preserves premise member located.entry.invariant.state.runtime setup.allocationExtension
        setup.preservation (extraHeld premise member)
  -- The application, with the caller's locals and the reserved blocks kept.
  obtain ⟨closureValue, restValues, values_eq⟩ :
      ∃ closureValue restValues, setup.argumentValues = closureValue :: restValues := by
    have related := setup.argumentsRelated
    revert related
    cases setup.argumentValues with
    | nil => intro related; cases related
    | cons closureValue restValues => intro _; exact ⟨closureValue, restValues, rfl⟩
  have related :
      setup.laterAllocation.ArgumentsRelation (closureSource :: values)
        (closureValue :: restValues) :=
    values_eq ▸ setup.argumentsRelated
  obtain ⟨resultValue, callMemory, laterAllocation, external, extension, frame, relation,
      callCounts, closuresAfter, extraAfter, valueRelated⟩ :=
    run arity arity_eq (fun block => LocalBlock targetLocals block ∨ reserved block)
      setup.laterAllocation setup.finalMemory closureValue restValues
      { setup.finalRelation.runtime with
        avoidsReserved := fun address below member =>
          member.elim (setup.finalRelation.runtime.avoidsReserved address below)
            (setupAvoids address below) }
      setupCounts setupClosures
      (fun premise member =>
        (List.mem_append.mp member).elim (setupExtra premise) fun listed =>
          rooted premise listed ⟨reservedValid, rootAvoids, rootBelow, localsUnreserved⟩
            (rootExtension.trans setup.allocationExtension) setupFrame)
      (fun block member =>
        member.elim (fun ⟨_, _, lookup⟩ => setup.finalRelation.callerLocals.blockValid lookup)
          (fun isReserved => setupFrame.validBlock (reservedValid block isReserved)))
      related
  rw [← values_eq] at external
  have valueTyped : GeneratedValueType value declaration.type :=
    GeneratedValueType.of_isObject (resultsObjects applied) objectType
  have callRelation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        laterAllocation evaluatedState callMemory :=
    ⟨{ relation with
        avoidsReserved := fun address below member =>
          relation.avoidsReserved address below (Or.inl member) },
      setup.finalRelation.callerLocals.ofPreservesReservedBlocks frame
        (fun lookup => Or.inl ⟨_, _, lookup⟩)⟩
  -- The store into the destination local.
  obtain ⟨finalMemory, assignResult⟩ :=
    callRelation.callerLocals.toStoresAvailable.scalar (value := resultValue) byValue
      destinationLookup
  have assignment :
      Memory.assign program.composites destination.generatedLocal.binding.type callMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield resultValue finalMemory := by
    simpa [clightModel] using assignResult
  have resultCasted :
      ClightSemantics.CastedValue (clightModel program runtime)
        destination.generatedLocal.binding.type resultValue := by
    intro memory
    exact Scalar.cast_canonical (Memory.scalarContext program.composites)
      (valueTyped.canonicalFor destination.typeEmission destination.generatedLocal.typeTranslation
        valueRelated.representation)
  let outcome :
      LetCallOutcome program runtime projectionIds targetLocals setup.laterAllocation sourceState
        evaluatedState setup.finalMemory (setup.rebaseDestination destination) value :=
    { resultValue
      laterAllocation
      callMemory
      finalMemory
      block := destinationBlock
      initialRelation := setup.finalRelation
      allocationExtension := extension
      frame :=
        { frontierMonotone := frame.frontierMonotone
          agrees := fun block member => frame.agrees block (Or.inl member) }
      destinationLookup
      assignment
      valueRelated
      byValue
      casted := resultCasted
      evaluatedRead_eq := keepsReads
      finalRelation :=
        callRelation.writeAssignLocal destinationLookup declaration.fvarId value assignment }
  have childCounts :
      CountsReady headroom outcome.laterAllocation
        (evaluatedState.write declaration.fvarId value) outcome.finalMemory :=
    outcome.countsReady_of_callMemory callCounts
  have childClosures :
      EmbeddedClosureHeapRelation outcome.laterAllocation.embedding code
        (evaluatedState.write declaration.fvarId value).heap outcome.finalMemory :=
    closuresAfter.ofAgreesAt (Memory.nextBlock_assignLocation assignment)
      (fun address _ lookup =>
        Memory.assignLocation_agreesAt_of_ne
          (fun same =>
            relation.avoidsReserved address (relation.heapAddressBelow lookup)
              (Or.inl
                ⟨destination.generatedLocal.binding.identifier,
                  destination.generatedLocal.binding.type, by
                    rw [same]
                    exact destinationLookup⟩))
          assignment)
  have childExtra :
      ∀ premise ∈ extra,
        premise outcome.laterAllocation (evaluatedState.write declaration.fvarId value)
          outcome.finalMemory :=
    fun premise member =>
      letAssigns premise member callRelation.runtime outcome.finalRelation.runtime rfl
        (BlockAllocation.Extends.refl _) (Memory.State.PreservesExistingBlocks.refl _)
        destinationLookup assignment
        (extraAfter premise (List.mem_append_left _ member))
  -- The target steps of the statement.
  have destinationExprType :
      (ToClight.localExpr destination.generatedLocal.binding).typeOf =
        destination.generatedLocal.binding.type := by
    rw [ToClight.localExpr, destination.generatedLocal.kind]
    rfl
  have lvalue :
      ClightSemantics.EvalLValue (clightModel program runtime) targetLocals
        (setup.finalTemps.set fresh.identifier resultValue) callMemory
        (ToClight.localExpr destination.generatedLocal.binding) destinationBlock
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      (ClightSemantics.EvalLValue.local
        (temps := setup.finalTemps.set fresh.identifier resultValue)
        (memory := callMemory) destinationLookup)
  have cast :
      (clightModel program runtime).cast resultValue
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
          (ToClight.localExpr destination.generatedLocal.binding).typeOf callMemory =
        some resultValue := by
    rw [destinationExprType, ← destinationType]
    exact resultCasted callMemory
  have modelAssignment :
      (clightModel program runtime).assign
          (ToClight.localExpr destination.generatedLocal.binding).typeOf callMemory
          destinationBlock (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield resultValue finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind, Clight.Expr.typeOf,
      clightModel] using assignment
  let continuation : ClightSemantics.Continuation (clightModel program runtime) :=
    .sequence (Clight.Statement.sourceSeq (childClight ++ clightTail)) executionContinuation
  have resolution := target setup.finalTemps setup.finalMemory
  have findFunction :
      (clightModel program runtime).findFunction resolution.target.functionValue =
        some
          (.external (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arity)
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
            Clight.defaultCallingConvention) := by
    rw [resolution.target.findFunction, resolution.calledFunction_eq]
    rfl
  have callSteps :
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing lowered.function
          (.call (some fresh.identifier)
            (.variable header.identifier
              (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context arity))
            setup.clightArguments)
          (.sequence
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
            continuation)
          targetLocals setup.finalTemps setup.finalMemory)
        _
        (.executing lowered.function .skip
          (.sequence
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
            continuation)
          targetLocals (setup.finalTemps.set fresh.identifier resultValue) callMemory) :=
    .cons
      (.call resolution.target.classify resolution.target.evaluateFunction
        setup.argumentEvaluation findFunction rfl)
      (.cons (.externalFunction external) (.single .returnState))
  obtain ⟨setupTraces, setupSteps⟩ :=
    (setup.setup_runs lowered.function)
      (.sequence
        (.call (some fresh.identifier)
          (.variable header.identifier
            (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context arity))
          setup.clightArguments)
        (.sequence
          (.assign (ToClight.localExpr destination.generatedLocal.binding)
            (.tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
          continuation))
  have steps :
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.executing lowered.function
          (.sequence
            (.sequence (Clight.Statement.makeSeq setup.setup)
              (.call (some fresh.identifier)
                (.variable header.identifier
                  (ClosureApplicationHeaderClight.fixedFunctionType LP64ClightContext.context
                    arity))
                setup.clightArguments))
            (.assign (ToClight.localExpr destination.generatedLocal.binding)
              (.tempVariable fresh.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))))
          (.sequence (Clight.Statement.sourceSeq (childClight ++ clightTail))
            executionContinuation)
          targetLocals targetTemps targetMemory)
        _
        (.executing lowered.function .skip
          (.sequence (Clight.Statement.sourceSeq (childClight ++ clightTail)) executionContinuation)
          targetLocals (setup.finalTemps.set fresh.identifier resultValue) finalMemory) :=
    ClightSemantics.Steps.sequence_then lowered.function _ _ continuation targetLocals
      targetLocals targetTemps (setup.finalTemps.set fresh.identifier resultValue) targetMemory
      callMemory _ _ _
      (ClightSemantics.Steps.sequence_then lowered.function _ _ _ targetLocals targetLocals
        targetTemps setup.finalTemps targetMemory setup.finalMemory _ _ _ setupSteps callSteps)
      (.single (.assign lvalue (.temp (by simp [ClightSemantics.TempEnvironment.set])) cast
        modelAssignment))
  -- The continuation.
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved outcome.finalMemory :=
    (setupFrame.trans
        { frontierMonotone := frame.frontierMonotone
          agrees := fun block member => frame.agrees block (Or.inr member) }).assignLocation
      (assignedMemory := outcome.finalMemory)
      (localsUnreserved outcome.destinationLookup) outcome.assignment
  have evaluatedTyped : SourceStateTyped directContext evaluatedState :=
    fun read => sourceTyped ((keepsReads _).symm.trans read)
  have childTyped :
      SourceStateTyped directContext
        (evaluatedState.write declaration.fvarId value) :=
    evaluatedTyped.writeEmitted destination.localEmission destination.typeEmission valueTyped
  obtain ⟨child⟩ :=
    withEntryPremises_iff.mp
      (nextRecursive reservedValid rootAvoids rootBelow localsUnreserved
        (located.afterSetupLetCall (targetTemps := setup.finalTemps) notTail prefixEmission
          statementLowering
          (by
            simp [Clight.StatementList.declaredLabels, Clight.Statement.declaredLabels,
              Clight.Statement.declaredLabels_makeSeq, setup.labelsEmpty])
          setup.variables_eq setup.allocationExtension setup.preservation outcome))
      (fun premise member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact childCounts
        rcases List.mem_cons.mp member with rfl | member
        · exact transport holds (CountsFit.of_countsReady counts) valueStep
        rcases List.mem_cons.mp member with rfl | member
        · exact childClosures
        · exact childExtra premise member)
      childTyped
      ((rootExtension.trans setup.allocationExtension).trans outcome.allocationExtension)
      childFrame nextExecution
  have childClight_eq : child.simulation.clightStatements = childClight := by
    have surface_eq : child.simulation.surfaceStatements = childStatements :=
      Except.ok.inj (child.simulation.emission.symm.trans childEmission)
    have childLowering := child.simulation.lowering
    rw [surface_eq] at childLowering
    simp only [childClight, childLowering]
  rw [← childClight_eq] at steps
  exact
    ⟨RecursiveSimulation.RecursiveBasicBlockSimulation.singleStatement child
      (.ordinaryLet notTail valueStep child.simulation.sourceExecution)
      (emitBasicBlock_let_singleton notTail prefixEmission child.simulation.emission)
      statementLowering steps (by simp)⟩

/--
**The closure-application `let` in the closure simulations at further entry premises**:
`LocatedRecursiveWith.closureApplicationLet` for `ClosureCountedRecursiveWith`, the simulations at
no Clight tail and no lexical root.
-/
theorem ClosureCountedRecursiveWith.closureApplicationLet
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {runtimeHeader : Program.HeaderBoundary}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {closure : FVarId}
    {arguments : Array (Arg .impure)}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        ClosureApplicationExecution.FixedResolvedTarget (clightModel program runtime) targetLocals
          temps memory LP64ClightContext.context arity header)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (bounded : arguments.size ≤ directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (applications :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure headroom
        extra)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact extra next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra (.let declaration next) :=
  LocatedRecursiveWith.closureApplicationLet (within := []) header value_eq size_eq objectType
    notTail target argumentsSetup bounded argumentTypes (by rwa [List.append_nil]) resultsObjects
    transport preserves letAssigns (fun _ listed => nomatch listed) nextRecursive

namespace LocatedEntryRelation

/--
**The counted recursive simulation step of a closure-application `let`.**

For a `let x := f y₁ … yₙ` (`declaration.value = .fvar closure arguments`, `n = arity.value`) of
an object type in the generated function `lowered.function`, every `ClosureCountedRecursive`
simulation of the continuation `next` at headroom `headroom` and fact `nextFact` extends to the
`let` at the same headroom and fact `fact`, at every result relation, if

* the `let` is not a self tail call (`notTail`);
* the helper `lean_apply_n` of the header certificate `header` resolves from every temporaries
  and memory of the function (`target`; `Closure.applicationTarget_of_function_entry` gives it
  from the program certificate);
* `f, y₁, …, yₙ` have a `CallArgumentsSetup` at `n + 1` object pointers in every state of the
  `let` (`argumentsSetup`; `callArgumentsSetups_of_variables` gives it from `argumentTypes` when
  no argument is erased);
* `n ≤ directContext.closureMaxArgs` (`bounded`) and `f, y₁, …, yₙ` have object-pointer Clight
  types (`argumentTypes`), so the `let` lowers to the setup, the call of `lean_apply_n` into a
  fresh temporary and the store of the temporary (`closureApplicationLowering`);
* every source application of the model refines the external call of `lean_apply_n` at headroom
  `headroom` (`applications`), and returns an object (`resultsObjects`);
* the evaluation of the `let` from a state of `fact` whose objects have room for `headroom` more
  references ends, with the result written, in a state of `nextFact` (`transport`).

The setup keeps every existing block, so it keeps the counts, the closure blocks and the `reserved`
blocks; the application is used with the caller's locals and the `reserved` blocks, which the
world after the setup avoids, so the call keeps both; the result is then stored in the destination
local, whose block is the image of no heap address. It is
`ClosureCountedRecursiveWith.closureApplicationLet` at no further entry premise.
-/
theorem countedClosureApplicationLetRecursive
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {runtimeHeader : Program.HeaderBoundary}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {closure : FVarId}
    {arguments : Array (Arg .impure)}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader arity)
    (value_eq : declaration.value = .fvar closure arguments)
    (size_eq : arguments.size = arity.value)
    (objectType : Direct.ofImpureType declaration.type = .ok Surface.CType.leanObjectPointer)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        ClosureApplicationExecution.FixedResolvedTarget (clightModel program runtime) targetLocals
          temps memory LP64ClightContext.context arity header)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (bounded : arguments.size ≤ directContext.closureMaxArgs)
    (argumentTypes :
      CallArgumentTypes directContext (.fvar closure :: arguments.toList)
        (List.replicate (arity.value + 1)
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)))
    (applications :
      CountedApplicationsRefine runtime projectionIds code primitives.applyClosure headroom)
    (resultsObjects :
      ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
        {state finalState : Runtime.State} {result : Runtime.Value},
        primitives.applyClosure closureValue values state finalState result → result.IsObject)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState → CountsFit headroom sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact next) :
    ClosureCountedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact (.let declaration next) :=
  ClosureCountedRecursiveWith.closureApplicationLet header value_eq size_eq objectType notTail
    target argumentsSetup bounded argumentTypes applications resultsObjects transport
    (fun _ member => nomatch member)
    (fun _ member => nomatch member) nextRecursive

end LocatedEntryRelation

/-- A matched saturating application returns the result of a call of `call`
(`exclusiveApplyClosure` and `sharedApplyClosure`), so its result is an object when every result
of `call` is one: the premise `resultsObjects` of
`LocatedEntryRelation.countedClosureApplicationLetRecursive` at `MatchedApplyClosure call`. -/
theorem MatchedApplyClosure.isObject
    {call : Name → List Runtime.Value → Runtime.State → Runtime.State → Runtime.Value → Prop}
    (results :
      ∀ {name : Name} {arguments : List Runtime.Value} {state finalState : Runtime.State}
        {result : Runtime.Value}, call name arguments state finalState result → result.IsObject)
    {closure : Runtime.Value} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (applied : MatchedApplyClosure call closure arguments state finalState result) :
    result.IsObject := by
  rcases applied with
    ⟨_, _, _, _, _, _, _, _, _, _, run⟩ |
      ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, run⟩, -⟩
  · exact results run
  · exact results run

/--
`ClosureCountedCallRun program runtime projectionIds function resultTyped code headroom arguments
state finalState result` is `EntryCountedCallRun program runtime projectionIds function
resultTyped headroom arguments state finalState result` from the callers whose memory also relates
every closure object of `state` to the block its address maps to by `code`
(`EmbeddedClosureHeapRelation`): for every set `reserved` of caller blocks, world `allocation` and
memory `memory` with `AllocationStateRelation`, `CountsReady headroom` and the closure blocks
between `state` and `memory`, every `reserved` block valid, argument values related to `arguments`
and fixed by the cast to the parameter types of `function`, and every caller frame, the call of
`function` steps back to the caller's frame with the result in the temporary, in a memory that
keeps the `reserved` blocks, related to `finalState` in a world extending `allocation`, with the
result value related to `result`, and `result` satisfies `resultTyped`. Compiler IR → C refinement.
-/
def ClosureCountedCallRun
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (function : Clight.Function)
    (resultTyped : Runtime.Value → Prop)
    (code : Name → Value)
    (headroom : Nat)
    (arguments : List Runtime.Value)
    (state finalState : Runtime.State)
    (result : Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (continuation : ClightSemantics.Continuation (clightModel program runtime))
    (temporary : Clight.Ident),
    AllocationStateRelation projectionIds reserved allocation state memory →
    CountsReady headroom allocation state memory →
    EmbeddedClosureHeapRelation allocation.embedding code state.heap memory →
    (∀ block, reserved block → memory.validBlock block) →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program runtime memory (function.parameters.map Prod.snd) argumentValues →
    ClightCallReturns program runtime projectionIds reserved reserved function argumentValues caller
        callerLocals callerTemps continuation temporary memory allocation resultTyped finalState
        result

/-- Every `EntryCountedCallRun` is a `ClosureCountedCallRun` at every `code`: the further premise
on the closure blocks of the caller weakens it. -/
theorem EntryCountedCallRun.closureCountedCallRun
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom : Nat}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      EntryCountedCallRun program runtime projectionIds function resultTyped headroom arguments
        state finalState result)
    (code : Name → Value) :
    ClosureCountedCallRun program runtime projectionIds function resultTyped code headroom
      arguments state finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts _ =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts

/--
**The counted call of a generated function whose body applies closures, at every result
relation.**

`CountedClightCallRunAboveTo.of_closureCountedRecursiveWith` at every result relation
`resultRelation` of the body (framed by the `reserved` blocks of the root memory and the
declaration's result type) whose relation of `.returned result bodyState` to a Clight state is a
return to `stop` in a final world extending the root world, in which `AllocationStateRelation`
relates `bodyState` to the final memory at the blocks of the entry locals, `CountsReady
finalHeadroom` and `after` hold at `Source.Model.leave state bodyState`, and the returned value is
related to `result` (`returned`): the call ends at a memory with `CountsReady finalHeadroom` and
`after`. It is `GeneratedCallee.returning_of_bodyRecursiveWith` at the entry premise of the
counts, the closure blocks and `extra`, rebased onto the caller's frame (`Steps.callReturn`). This
holds for every declaration, every such `extra`, result relation and `after`.
-/
theorem CountedClightCallRunAboveTo.of_closureCountedRecursiveOn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {code : Name → Value}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ClightSemantics.LocalEnvironment (clightModel program runtime) → BlockAllocation →
        ExecResult (Runtime.model primitives) →
          ClightSemantics.State (clightModel program runtime) → Prop}
    {after : BlockAllocation → Runtime.State → Memory.State → Prop}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          ClosureCountedRecursiveWith program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory JoinEnv.empty (.returned result bodyState)
            (FramedResultRelation reserved rootMemory callee.declaration.type
              (resultRelation entryLocals rootAllocation))
            code headroom fact extra callee.code)
    (returned :
      ∀ entryLocals rootAllocation target,
        resultRelation entryLocals rootAllocation (.returned result bodyState) target →
          ∃ resultValue finalMemory finalAllocation,
            target = .returning resultValue .stop finalMemory ∧
              rootAllocation.Extends finalAllocation ∧
              AllocationStateRelation projectionIds (LocalBlock entryLocals) finalAllocation
                bodyState finalMemory ∧
              (CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState)
                  finalMemory ∧
                after finalAllocation (Source.Model.leave state bodyState) finalMemory) ∧
              finalAllocation.ValueRelation result resultValue)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (heaps :
      ∀ premise ∈ extra, ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        premise allocation source memory → later.heap = source.heap →
          premise allocation later memory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      after program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary _ relation counts held valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, final, valueRelated, resultTyped⟩ :=
    callee.returning_of_bodyRecursiveWith
      (ready := fun entryAllocation sourceState entryMemory =>
        CountsReady headroom entryAllocation sourceState entryMemory ∧
          EmbeddedClosureHeapRelation entryAllocation.embedding code sourceState.heap
            entryMemory ∧
          ∀ premise ∈ extra, premise entryAllocation sourceState entryMemory)
      (resultRelation := resultRelation)
      (final := fun finalAllocation finalMemory =>
        CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState)
            finalMemory ∧
          after finalAllocation (Source.Model.leave state bodyState) finalMemory)
      (by
        intro entryLocals entry rootAllocation reserved rootMemory reservedValid rootAvoids
          rootBelow localsUnreserved _ _ _ _ _ located ready entryFact typed extension frame
          execution
        exact withEntryPremises_iff.mp
          (recursive entryLocals entry rootAllocation reserved rootMemory reservedValid
            rootAvoids rootBelow localsUnreserved located ready.1 entryFact ready.2.1)
          ready.2.2 typed extension frame execution)
      returned bound typed entryFact execution reserved allocation memory argumentValues relation
      (fun _ _ extension preservation => by
        have heapEq := (Runtime.State.heap_next_of_bindParams bound).1
        refine ⟨counts.of_bindParams relation bound extension preservation, ?_,
          fun premise member =>
            heaps premise member
              (preserves premise member relation extension preservation (held.2 premise member))
              heapEq⟩
        rw [heapEq]
        exact held.1.transport (fun _ _ lookup => relation.heapAddressBelow lookup) extension
          preservation)
      valid related casted
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, final.1, final.2, valueRelated, resultTyped⟩

/--
**The counted call of a generated function whose body applies closures, at further entry
premises.**

Let `callee` be a generated function whose body `callee.code` has a `ClosureCountedRecursiveWith`
simulation called with `stop`, at `code`, headroom `headroom`, fact `fact` and further entry
premises `extra`, to the counted result relation (`CountedResultRelation` at `finalHeadroom`,
framed by the `reserved` blocks of the root memory and the declaration's result type), for every
entry locals allocated by the function entry of `callee.lowered.function`, root world, `reserved`
blocks and root memory, of the source run to `.returned result bodyState`. Let every member of
`extra` survive target-only activity that preserves every existing block (`preserves`, as
`KeepsPreserveTarget`) and read the source state only through its heap (`heaps`). When
`bindParams` binds the parameters of `callee.declaration` to `arguments` in the frame
`Source.Model.enter state`, giving a source state typed by the body's context that satisfies
`fact`, and the body runs from it to `result` in `bodyState`, the Clight function
`callee.lowered.function` has, from the caller worlds of every `above`, a
`CountedClightCallRunAboveTo` from `headroom` to `finalHeadroom` from the arguments that its C
definition takes (`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with
`result`, which has the generated type of `callee.declaration.type`: from every caller memory with
the counts, the closure blocks of `state` at `code` and every member of `extra`, to a memory with
`CountsReady finalHeadroom`, with no closure facts after the return. The caller's premises reach
the callee's entry, as the function entry keeps every existing block and binding the parameters
keeps the heap (`CountsReady.of_bindParams`, `EmbeddedClosureHeapRelation.transport`, `preserves`
and `heaps`). It is `CountedClightCallRunAboveTo.of_closureCountedRecursiveOn` at the counted result
relation and `after := True`. This holds for every declaration and every such `extra`; at
`extra := []` it is `CountedClightCallRunAboveTo.of_closureCountedRecursive`.
-/
theorem CountedClightCallRunAboveTo.of_closureCountedRecursiveWith
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {code : Name → Value}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          ClosureCountedRecursiveWith program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory JoinEnv.empty (.returned result bodyState)
            (FramedResultRelation reserved rootMemory callee.declaration.type
              (CountedResultRelation program runtime primitives projectionIds .stop entryLocals
                rootAllocation finalHeadroom))
            code headroom fact extra callee.code)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (heaps :
      ∀ premise ∈ extra, ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        premise allocation source memory → later.heap = source.heap →
          premise allocation later memory)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallRunAboveTo.of_closureCountedRecursiveOn callee above (after := fun _ _ _ => True)
    recursive
    (fun _ _ target resultRelated => by
      cases target with
      | returning resultValue returnContinuation finalMemory =>
          obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
            resultRelated
          exact
            ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
              ⟨fun address object lookup => finalCounts address object lookup, trivial⟩,
              valueRelated⟩
      | _ => cases resultRelated)
    preserves heaps bound typed entryFact execution

/--
**The counted call of a generated function whose body applies closures (compiler IR → C refinement).**

Let `callee` be a generated function whose body `callee.code` has a `ClosureCountedRecursive`
simulation called with `stop`, at `code`, headroom `headroom` and fact `fact`, to the counted
result relation (`CountedResultRelation` at `finalHeadroom`, framed by the `reserved` blocks of the
root memory and the declaration's result type), for every entry locals allocated by the function
entry of `callee.lowered.function`, root world, `reserved` blocks and root memory, of the source
run to `.returned result bodyState`. When `bindParams` binds the parameters of
`callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving a source state
typed by the body's context that satisfies `fact`, and the body runs from it to `result` in
`bodyState`, the Clight function `callee.lowered.function` has, from the caller worlds of every
`above`, a `CountedClightCallRunAboveTo` from `headroom` to `finalHeadroom` from the arguments
that its C definition takes, the entries of `arguments` at the parameters that are not void
(`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`, which has
the generated type of `callee.declaration.type`: from every caller memory with the counts and the
closure blocks of `state` at `code`, to a memory with `CountsReady finalHeadroom` (leaving the
frame keeps the heap), with no closure facts after the return. It is
`CountedClightCallRunAboveTo.of_closureCountedRecursiveWith` at `extra := []`. This holds for
every declaration, with or without void parameters; `CountedClightCallRunAboveTo.allArguments`
gives the call from all of `arguments`.
-/
theorem CountedClightCallRunAboveTo.of_closureCountedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {code : Name → Value}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          ClosureCountedRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory JoinEnv.empty (.returned result bodyState)
            (FramedResultRelation reserved rootMemory callee.declaration.type
              (CountedResultRelation program runtime primitives projectionIds .stop entryLocals
                rootAllocation finalHeadroom))
            code headroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary aboveHolds relation counts closures valid related casted
  exact CountedClightCallRunAboveTo.of_closureCountedRecursiveWith callee above
    (fun entryLocals entry rootAllocation reserved rootMemory =>
      recursive entryLocals entry rootAllocation reserved rootMemory)
    (fun _ member => nomatch member) (fun _ member => nomatch member) bound typed entryFact
    execution reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary aboveHolds relation counts ⟨closures, fun _ member => nomatch member⟩
    valid related casted

/--
A `CountedClightCallRunAboveTo` of a Clight function with one C parameter per parameter of
`parameters` that is not void, from the entries of a list `arguments` (one entry per parameter) at
the parameters that are not void (`nonvoidEntries`), is its `CountedClightCallRunAboveTo` from
`arguments`: argument values related to `arguments` and cast to the C parameters are as many as
the parameters that are not void and as the parameters, so no parameter is void and
`nonvoidEntries` keeps every argument (`BlockAllocation.ArgumentsRelation.nonvoid`). With a void
parameter there are no such argument values, and the conclusion holds vacuously.
-/
theorem CountedClightCallRunAboveTo.allArguments
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {good after : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run :
      CountedClightCallRunAboveTo above good after program runtime projectionIds function
        resultTyped headroom finalHeadroom (nonvoidEntries parameters arguments) state finalState
        result) :
    CountedClightCallRunAboveTo above good after program runtime projectionIds function
      resultTyped headroom finalHeadroom arguments state finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary aboveHolds relation counts goodHolds valid related casted =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary aboveHolds relation counts goodHolds valid (related.nonvoid length filtered casted)
      casted

/-- A counted call run from every caller whose memory relates the closure objects of the source
heap to their blocks by `code`, to any final premise `after` and headroom `finalHeadroom`, is a
`ClosureCountedCallRun` at `code` and its entry headroom: the counts and `after` at the return are
dropped. -/
theorem ClosureCountedCallRun.of_aboveTo {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop} {code : Name → Value}
    {headroom finalHeadroom : Nat}
    {after : BlockAllocation → Runtime.State → Memory.State → Prop}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (run :
      CountedClightCallRunAboveTo (fun _ _ _ => True)
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        after program runtime projectionIds function resultTyped headroom finalHeadroom arguments
        state finalState result) :
    ClosureCountedCallRun program runtime projectionIds function resultTyped code headroom
      arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation counts closures valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, -, -, valueRelated, resultTyped⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary trivial relation counts closures valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, finalRelation,
    valueRelated, resultTyped⟩

/--
**The call of a generated function whose body applies closures (compiler IR → C refinement).**

Let `callee` be a generated function whose body `callee.code` has a `ClosureCountedRecursive`
simulation called with `stop`, at `code`, headroom `headroom` and fact `fact`, to the counted
result relation (`CountedResultRelation`, framed by the `reserved` blocks of the root memory and
the declaration's result type), for every entry locals allocated by the function entry of
`callee.lowered.function`, root world, `reserved` blocks and root memory, of the source run to
`.returned result bodyState`. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `ClosureCountedCallRun` at `code` and `headroom` from
the entries of `arguments` at the parameters that are not void (`nonvoidEntries`), from
`state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of
`callee.declaration.type`. It is `CountedClightCallRunAboveTo.of_closureCountedRecursive` without
the counts after the return (`ClosureCountedCallRun.of_aboveTo`).
-/
theorem ClosureCountedCallRun.of_closureCountedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : Runtime.Primitives} {code : Name → Value}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          ClosureCountedRecursive program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
            rootMemory JoinEnv.empty (.returned result bodyState)
            (FramedResultRelation reserved rootMemory callee.declaration.type
              (CountedResultRelation program runtime primitives projectionIds .stop entryLocals
                rootAllocation finalHeadroom))
            code headroom fact callee.code)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClosureCountedCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) code headroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  .of_aboveTo
    (CountedClightCallRunAboveTo.of_closureCountedRecursive callee (fun _ _ _ => True) recursive
      bound typed entryFact execution)

end CertiLean.CompCert.V318.Concrete.Runtime
