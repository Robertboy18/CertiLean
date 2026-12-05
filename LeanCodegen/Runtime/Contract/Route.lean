/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Runtime.Contract.Call
import LeanCodegen.Simulation.Concrete.Body.Callee

/-!
# The call knot under an invariant

`callsRefine_closeCalls` (Simulation/Concrete/Call/Module.lean) closes the calls of a module:
from the refinement of its primitive calls at every world (`CallsRefine`) and of its bodies
(`BodiesRefine`), every typed closed call is a `ModuleCallRun`. The calls of the `Nat`
comparisons refine only at the worlds and memories that the ghost of the contracts ties
(`CallsRefineAt (MpzTied ghost entry)`, `NatComparison.callsRefineAt_prim`), so this module
states the knot at an invariant `good` of the world, the source state and the memory
(`ClightCallRunAt`, `ModuleCallRunAt` and `CallsRefineAt`, Simulation/Concrete/Call/Module.lean):

* `ClightCallRunAt.mono`: a call run under `good` with a weaker result predicate;
* `BodiesRefineAt good`: `BodiesRefine` with the call relations whose typed calls refine
  under `good` and the bodies' call runs under `good`;
* `moduleCallRunAt_of_closedCall` and `callsRefineAt_closeCalls`: from
  `CallsRefineAt good` of the primitive calls and `BodiesRefineAt good`, every typed closed
  call is a `ModuleCallRunAt good`, by `Source.closedCall_induction` as for
  `moduleCallRun_of_closedCall`.

The bodies of the contract route (`ContractLine.check excluded`, whose full applications avoid the
names `excluded`) refine by `CalleeBodyReady.framedLocatedRecursive_mpzTied` at the memory-reading
entry premise `MpzTied ghost entry` under `CallsRefineAt (MpzTied ghost entry)`, for every list
`excluded` (`[]` included, so the body may call `Int.ofNat`) and every ghost with the frame law;
`MpzTied.write_of_assignLocation` carries the tie across the store of a local and
`MpzTied.freeList` across the release of the local blocks at the `return`.
`ClightCallRunAt.of_locatedRecursive` turns it into the tied call run of the body
(`ClightCallRunAt (MpzTied ghost entry)`).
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
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/-- A call run under `good` is one with every result predicate that its result predicate gives
for the result. -/
theorem ClightCallRunAt.mono
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : LeanCodegen.Runtime.Value → Prop}
    {arguments : List LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (weaken : resultTyped result → weaker result)
    (run :
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result) :
    ClightCallRunAt good program runtime projectionIds function weaker arguments state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      finalHolds, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    finalHolds, valueRelated, weaken typed⟩

/--
`BodiesRefine` under the invariant `good` of the memory: for every call relation `R` contained in
the closed calls of the module `P` whose typed calls refine under `good` (`CallsRefineAt`), every
terminating run of the body of a declaration of `P` under `R`, entered with arguments of the
parameter types, is a `ClightCallRunAt good` of the declaration's function in `functions` whose
result has the generated type of the declaration's result type.
-/
def BodiesRefineAt
    (good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : LeanCodegen.Runtime.Primitives)
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ R : Source.CallRel (LeanCodegen.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := LeanCodegen.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave name arguments state finalState result) →
    CallsRefineAt good program runtime projectionIds P functions R →
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (LeanCodegen.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (LeanCodegen.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
          result

/--
**The call knot under an invariant of the memory.** If the typed primitive calls refine under `good`
(`CallsRefineAt good P functions primitives.call`) and the bodies of `P` refine under `good`
(`BodiesRefineAt`), every typed closed call of `P` over `primitives.call` is a
`ModuleCallRunAt good`: it keeps the caller's local reads, and the function that `functions`
maps the called name to runs on Clight from every caller world and state of `good`, to a final
world and state of `good`, with a result of the generated type of the called declaration's result
type.
-/
theorem moduleCallRunAt_of_closedCall
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineAt good program runtime projectionIds P functions primitives.call)
    (bodies : BodiesRefineAt good program runtime projectionIds P primitives functions)
    {name : Name} {arguments : List LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value}
    (call :
      typedCalls P
        (Source.closedCall (rt := LeanCodegen.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)
        name arguments state finalState result) :
    ModuleCallRunAt good program runtime projectionIds P functions name arguments state
      finalState result := by
  refine Source.closedCall_induction
    (T := fun name arguments state finalState result =>
      ModuleArgumentsTyped P name arguments →
        ModuleCallRunAt good program runtime projectionIds P functions name arguments state
          finalState result)
    ?_ ?_ call.2 call.1
  · intro name arguments state finalState result primitive typed
    exact primitiveRuns name arguments state finalState result ⟨typed, primitive⟩
  · intro R closed refined d member body value arguments state entryState result bodyState
      bound execution typed function mapped
    exact ⟨fun _ => rfl,
      (bodies R closed (fun _ _ _ _ _ call => refined _ _ _ _ _ call.2 call.1) d member body value
        function mapped arguments state entryState result bodyState (typed d member rfl) bound
        execution).mono fun resultTyped _ => ⟨d, member, rfl, resultTyped⟩⟩

/-- Under the hypotheses of `moduleCallRunAt_of_closedCall` for the primitives with the partial
applications at the arities of `P`, the typed calls of the model of `closeCalls P primitives`
refine under `good`. -/
theorem callsRefineAt_closeCalls
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (primitiveRuns :
      CallsRefineAt good program runtime projectionIds P functions primitives.call)
    (bodies :
      BodiesRefineAt good program runtime projectionIds P
        (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions) :
    CallsRefineAt good program runtime projectionIds P functions
      (primitives.closeCalls P).call :=
  fun _ _ _ _ _ call =>
    moduleCallRunAt_of_closedCall
      (primitives := primitives.withPartialApply (GlobalInfo.ofDecls P)) primitiveRuns bodies call

/-! ## The bodies of the contract route -/

/-- The `let` values of the contract route in the module `P` outside the names `excluded`: the
erased value, object projections, the literals other than strings and `Nat` literals at or above
`2 ^ 63`, full applications of a name that no declaration of `P` has and that is not in
`excluded` (the once reads of closed terms among them), and constructors with at least one field
(`lean_alloc_ctor`). The route under the memory-reading invariant holds at every list
(`framedLocatedRecursive_mpzTied`), `[]` included, so that a body may call `Int.ofNat`. -/
def ContractLine.checkValue (excluded : List Name) (P : List (Decl .impure)) :
    LetValue .impure → Bool
  | .erased | .oproj .. => true
  | .lit (.nat value) => decide (value < 2 ^ 63)
  | .lit (.str _) => false
  | .lit _ => true
  | .fap name _ => !(P.any fun d => d.name == name) && !(excluded.contains name)
  | .ctor info .. => !(info.size == 0 && info.usize == 0 && info.ssize == 0)
  | _ => false

mutual

/-- Whether a body is made of `let`s whose values pass `ContractLine.checkValue excluded P`,
persistent increments (no C statement), `cases` blocks that the emitter lowers to a C `if`
(`caseAlternativesUseSwitch` is `false`) whose arms pass the test, `return`s and
`unreachable`s. -/
def ContractLine.check (excluded : List Name) (P : List (Decl .impure)) : Code .impure → Bool
  | .return _ | .unreach _ => true
  | .let declaration next =>
      ContractLine.checkValue excluded P declaration.value && ContractLine.check excluded P next
  | .inc _ _ _ persistent next _ => persistent && ContractLine.check excluded P next
  | .cases (.mk _ _ _ ⟨alternatives⟩) =>
      !caseAlternativesUseSwitch alternatives &&
        ContractLine.checkAlternativeList excluded P alternatives
  | _ => false

/-- Whether the arm of every alternative of a list passes `ContractLine.check`. -/
def ContractLine.checkAlternativeList (excluded : List Name) (P : List (Decl .impure)) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      ContractLine.checkAlternative excluded P alternative &&
        ContractLine.checkAlternativeList excluded P alternatives

/-- Whether the arm of an alternative passes `ContractLine.check`. -/
def ContractLine.checkAlternative (excluded : List Name) (P : List (Decl .impure)) :
    Alt .impure → Bool
  | .alt _ _ code _ => ContractLine.check excluded P code
  | .ctorAlt _ code _ => ContractLine.check excluded P code
  | .default code => ContractLine.check excluded P code

end

/-- The arm of every alternative of a list that passes `ContractLine.checkAlternativeList` passes
`ContractLine.check`. -/
theorem ContractLine.check_of_checkAlternativeList {excluded : List Name}
    {P : List (Decl .impure)} :
    ∀ {alternatives : List (Alt .impure)},
      ContractLine.checkAlternativeList excluded P alternatives = true →
        ∀ alternative ∈ alternatives, ContractLine.check excluded P alternative.getCode = true
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [ContractLine.checkAlternativeList, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · cases alternative <;> exact checked.1
      · exact ContractLine.check_of_checkAlternativeList checked.2 alternative member

/-- A body that passes `ContractLine.check` starts with no scalar setter, so
`ScalarSetChain.strip` keeps it. -/
theorem ContractLine.strip_of_check {excluded : List Name} {P : List (Decl .impure)}
    {target : FVarId} {code : Code .impure} (line : ContractLine.check excluded P code = true) :
    ScalarSetChain.strip target code = code := by
  cases code <;> first | rfl | simp [ContractLine.check] at line

/-- A framed ghost stays tied across the write of a source local and the assignment of a local
block of the generated function: the block of an allocated source address is not a local block
(`AllocationStateRelation.heapBlock_not_reserved` after the assignment), so the assignment keeps
it (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem MpzTied.write_of_assignLocation {ghost : MpzGhost} (framed : ghost.Framed)
    {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {entry allocation : BlockAllocation} {state : LeanCodegen.Runtime.State}
    {memory laterMemory : Memory.State} {fvarId : FVarId} {value : LeanCodegen.Runtime.Value}
    {identifier : Clight.Ident} {block : Block} {localType assignedType : Clight.CType}
    {offset : Offset} {bitfield : Bitfield} {assigned : Value}
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory)
    (tied : MpzTied ghost entry allocation state memory) :
    MpzTied ghost entry allocation (state.write fvarId value) laterMemory :=
  ⟨tied.1, fun address _ _ below found payload => by
    have different : allocation.embedding address ≠ block := fun equal =>
      laterRelation.runtime.heapBlock_not_reserved found
        (by rw [equal]; exact laterRelation.localBlock lookup)
    rw [framed.agrees (Memory.assignLocation_agreesAt_of_ne different assignment)]
    exact tied.2 below found payload⟩

/-- A framed ghost stays tied across the release of blocks of `reserved` (`Memory.State.freeList`)
when the world maps no source address to a `reserved` block
(`Memory.State.freeList_agreesAt_of_blocks_ne`): the release of the local blocks of a generated
function at its return. -/
theorem MpzTied.freeList {ghost : MpzGhost} (framed : ghost.Framed)
    {entry allocation : BlockAllocation} {state : LeanCodegen.Runtime.State}
    {memory freed : Memory.State} {reserved : Block → Prop} {ranges : List (Block × Int × Int)}
    (avoids : allocation.embedding.Avoids reserved)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (tied : MpzTied ghost entry allocation state memory)
    (freedEquation : memory.freeList ranges = some freed) :
    MpzTied ghost entry allocation state freed :=
  ⟨tied.1, fun address _ _ below found payload => by
    rw [framed.agrees (memory.freeList_agreesAt_of_blocks_ne
      (fun range member equal => avoids address below
        (by rw [equal]; exact freedReserved range member)) freedEquation)]
    exact tied.2 below found payload⟩

/-- A framed ghost stays tied across the allocation of a constructor object and the write of a
source local, at every later world and every memory that keeps the block of each allocated source
address (`agrees`): the new object at `state.next` holds a constructor payload, which is no MPZ
object, and every older MPZ object keeps its block (`BlockAllocation.Extends.toBlock_eq`) and its
reading (`MpzGhost.Framed.agrees`). -/
theorem MpzTied.allocateConstructor {ghost : MpzGhost} (framed : ghost.Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {entry allocation laterAllocation : BlockAllocation} {state : LeanCodegen.Runtime.State}
    {memory laterMemory : Memory.State} {info : CtorInfo}
    {fields : List LeanCodegen.Runtime.Value} {fvarId : FVarId}
    {value : LeanCodegen.Runtime.Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : LeanCodegen.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address))
    (tied : MpzTied ghost entry allocation state memory) :
    MpzTied ghost entry laterAllocation
      ((state.allocateConstructor info fields).1.write fvarId value) laterMemory :=
  ⟨tied.1.trans extension, fun address object integer _ found payload => by
    by_cases fresh : address = state.next
    · subst fresh
      have allocated :
          (state.allocateConstructor info fields).1.heap state.next = some object := found
      rw [LeanCodegen.Runtime.State.allocateConstructor_lookup] at allocated
      cases allocated
      simp [LeanCodegen.Runtime.HeapObject.initialConstructor] at payload
    · have old : state.heap address = some object :=
        (LeanCodegen.Runtime.State.allocate_preserves_lookup state
          (LeanCodegen.Runtime.HeapObject.initialConstructor info fields) address
          fresh).symm.trans found
      have below := relation.heapAddressBelow old
      rw [extension.toBlock_eq below, framed.agrees (agrees old)]
      exact tied.2 below old payload⟩

/-- `ResultRelation` with the predicate `good` of the world, the source state and the memory at a
return: a returned source value and state related to a Clight `returning` state are related in a
world extending `rootAllocation` that relates the source state to the final memory, the source
value to the returned C value, and satisfies `good` with them. -/
def ResultRelationAt
    (good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (returnContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) :
    ExecResult (LeanCodegen.Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop :=
  fun sourceResult targetState =>
    ResultRelation program runtime primitives projectionIds returnContinuation targetLocals
        rootAllocation sourceResult targetState ∧
      ∀ value state targetValue continuation memory,
        sourceResult = .returned value state →
        targetState = .returning targetValue continuation memory →
        ∃ allocation, rootAllocation.Extends allocation ∧
          AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation state
            memory ∧
          allocation.ValueRelation value targetValue ∧ good allocation state memory

namespace LocatedRecursiveWith

/--
**A `return` at every frame, invariant, Clight tail and lexical root, with a predicate `good` at
the return.** `LocatedRecursiveWith.returnLocal` at the entry premise `good` and the result
relation `ResultRelationAt good`: the returned value and state are related in the world of the
entry, at the memory after the release of the callee's local blocks, which keeps `good` (`keep`,
an instance of which is `MpzTied.freeList`).
-/
theorem returnLocal_at
    {frame : Option RootFrame}
    {invariant : Option (LeanCodegen.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {fvarId : FVarId}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (keep :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : LeanCodegen.Runtime.State⦄
        ⦃memory freed : Memory.State⦄,
        allocation.embedding.Avoids (LocalBlock targetLocals) →
        memory.freeList (blocksOfLocals program.composites targetLocals) = some freed →
        good allocation state memory → good allocation state freed)
    (ready : RootFrame.ReturnReady frame directContext fvarId) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelationAt good program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.return fvarId) clightTail root [good] :=
  intro_entryPremise fun {_ _ _ targetMemory _} premises located holds sourceTyped _
      rootExtension preserved sourceExecution => by
    obtain ⟨sourceValue, sourceRead, rfl⟩ :=
      (Exec.return_iff _ _ _ _ _).mp sourceExecution
    rcases
        located.unanchored.entry.returnLeafResourcesOf (primitives := primitives)
          (functionEntry := Clight1FunctionEntry program runtime)
          (continuation := executionContinuation)
          (resultRelation := ResultRelationAt good program runtime primitives
            projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
          sourceTyped sourceRead fun cleanup valueRelated =>
            ⟨ResultRelation.returned rootExtension cleanup.state valueRelated,
              fun _ _ _ _ _ returned returning => by
                cases returned
                cases returning
                exact ⟨_, rootExtension, cleanup.state, valueRelated,
                  keep cleanup.state.avoidsReserved cleanup.freeLocals holds⟩⟩ with
      ⟨resources⟩
    rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
    · exact ⟨resources.recursive clightTail⟩
    have frame :
        rootMemory.PreservesReservedBlocks reserved resources.targetMemory :=
      Memory.State.PreservesReservedBlocks.freeList (reserved := reserved)
        (ranges := blocksOfLocals program.composites targetLocals)
        (memory := targetMemory) (freed := resources.targetMemory) preserved
        (fun range member => by
          obtain ⟨_, _, lookup⟩ := localBlock_of_mem_blocksOfLocals member
          exact premises.2.2.2 lookup)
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
            (ResultRelationAt good program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
        { resources with
          resultRelated := ⟨resources.resultRelated, fun _ _ _ returning => by
            cases returning
            exact frame, fun _ _ returned => by
            cases returned
            exact typed⟩ }
        clightTail⟩

/--
**An `unreachable` at every frame, invariant and lexical root, at a predicate `good`.**
`LocatedRecursiveWith.unreachable` at the entry premise `good` and the result relation
`ResultRelationAt good`: `.unreachable state` is not a returned value, so the condition of
`ResultRelationAt` at a return holds.
-/
theorem unreachable_at
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (LeanCodegen.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {root : Option LexicalRoot}
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (type : Lean.Expr) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelationAt good program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.unreach type) [] root [good] :=
  intro_entryPremise fun _ located _ _ _ rootExtension _ sourceExecution => by
    obtain rfl := (Exec.unreachable_iff _ _ _ _ _).mp sourceExecution
    rcases
        located.entry.unanchored.unreachableLeafResources (primitives := primitives)
          (functionEntry := Clight1FunctionEntry program runtime)
          (continuation := executionContinuation) environment header rootExtension with
      ⟨resources⟩
    have related :
        ResultRelationAt good program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation _ _ :=
      ⟨resources.resultRelated, fun _ _ _ _ _ returned => nomatch returned⟩
    rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
    · exact ⟨UnreachableLeafResources.recursive { resources with resultRelated := related }⟩
    exact
      ⟨UnreachableLeafResources.recursive
        (resultRelation :=
          FramedResultRelation reserved rootMemory returnType
            (ResultRelationAt good program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
        { resources with
          resultRelated :=
            ⟨related, fun _ _ _ returning => (nomatch returning),
              fun _ _ returned => (nomatch returned)⟩ }⟩

/-- `LocatedEntryRelation.persistentIncRecursive` at an entry premise `premise`: a persistent
increment `inc x n c true` keeps the world, the source state and the memory (the emitter prints
no statement for it), so `premise` at its entry is `premise` at the entry of its continuation
`next`, for every root frame, invariant, result relation and Clight tail. -/
theorem persistentInc_entryPremise
    {frame : Option RootFrame}
    {invariant : Option (LeanCodegen.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {resultRelation :
      ExecResult (LeanCodegen.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail none [premise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.inc objectId count check true next) clightTail none
      [premise] :=
  intro_entryPremise fun premises located entry typed holds extension preserved execution => by
    obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
      (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
    obtain rfl := LeanCodegen.Runtime.model_persistent_increment_state_eq primitives step
    obtain ⟨child⟩ := nextRecursive.elim_entryPremise premises
      (located.afterPersistent (.inl ⟨objectId, count, check, rfl⟩)) entry typed holds extension
      preserved nextExecution
    exact ⟨child.persistentIncrement valueRead step⟩

/-- The tied constructor step at the fixed runtime of the constructor edge
(`referenceConstructorLet_mpzTied`). -/
private theorem referenceConstructorLet_mpzTied_extend
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds))}
    {resultRelation :
      ExecResult (LeanCodegen.Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds)) →
          Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program
        (ConstructorRuntimeLayer.extend base program projectionIds) primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next [] none
        [MpzTied ghost entry]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program
      (ConstructorRuntimeLayer.extend base program projectionIds) primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) [] none
      [MpzTied ghost entry] := by
  refine intro_entryPremise ?_
  intro loweringState targetTemps allocation targetMemory sourceState premises located tied
    sourceTyped _ rootExtension rootFrame sourceExecution
  obtain ⟨reservedValid, -, -, localsUnreserved⟩ := id premises
  have rootFrame : rootMemory.PreservesReservedBlocks reserved targetMemory := rootFrame
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_constructor valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨edge⟩ :=
    environment.referenceConstructorEdge setterHeader sourceTyped located
      valueShape reference valueStep notTail
  have constructorStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.ctor info arguments) evaluatedState value := by
    simpa only [valueShape] using valueStep
  rcases
      (EvalLet.constructor_iff
        (Runtime.model primitives) sourceState evaluatedState declaration.type
        info arguments value).mp constructorStep with
    ⟨sourceArguments, argumentsEvaluated, sourceAllocation⟩
  change
    Runtime.ConstructorAllocation info sourceArguments sourceState
      evaluatedState value at sourceAllocation
  replace sourceAllocation :=
    Runtime.ConstructorAllocation.allocate_of_reference reference sourceAllocation
  have arguments_eq : sourceArguments = edge.sourceArguments :=
    EvalArgs.values_eq argumentsEvaluated edge.argumentsEvaluated
  subst arguments_eq
  have evaluatedState_eq :
      evaluatedState =
        (sourceState.allocateConstructor info edge.sourceArguments).1 := by
    exact (congrArg Prod.fst sourceAllocation).symm
  have value_eq :
      value = (sourceState.allocateConstructor info edge.sourceArguments).2 := by
    exact (congrArg Prod.snd sourceAllocation).symm
  subst evaluatedState
  subst value
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectType : Direct.isObjectType declaration.type = true :=
    lexicalEntry.objectRepresentationsReady.letDecl_value
      |>.referenceConstructorResult valueShape reference
  have allocatedTyped :
      SourceStateTyped directContext
        (sourceState.allocateConstructor info edge.sourceArguments).1 :=
    sourceTyped.ofReads fun fvarId =>
      LeanCodegen.Runtime.State.read_allocateConstructor sourceState info
        edge.sourceArguments fvarId
  have childTyped :
      SourceStateTyped directContext
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2) :=
    allocatedTyped.writeEmitted edge.destination.localEmission
      edge.destination.typeEmission
      (GeneratedValueType.heap sourceState.next declaration.type
        (Direct.ofImpureType_of_isObjectType declaration.type objectType))
  have targetNext_eq : targetMemory.nextBlock = allocation.targetNext :=
    located.entry.invariant.state.runtime.targetNext_eq
  have older :
      ∀ block, reserved block →
        targetMemory.validBlock block ∧ block ≠ allocation.targetNext := by
    intro block member
    have valid := rootFrame.validBlock (reservedValid block member)
    refine ⟨valid, fun equal => ?_⟩
    unfold Memory.State.validBlock at valid
    rw [equal, ← targetNext_eq] at valid
    exact Nat.lt_irrefl _ valid
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved edge.outcome.finalCursor.memory :=
    rootFrame.trans (edge.outcome.preservation older localsUnreserved)
  have relation := located.entry.invariant.state.runtime
  have childTied :
      MpzTied ghost entry edge.outcome.finalCursor.allocation
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2)
        edge.outcome.finalCursor.memory :=
    tied.allocateConstructor framed relation edge.outcome.allocationExtension
      (fun address _ found =>
        (edge.outcome.preservation (reserved := (· = allocation.embedding address))
          (fun block same => by
            subst same
            have valid := relation.heapBlockValid found
            refine ⟨valid, fun equal => ?_⟩
            unfold Memory.State.validBlock at valid
            rw [equal, ← targetNext_eq] at valid
            exact Nat.lt_irrefl _ valid)
          (fun lookup same => relation.heapBlock_not_reserved found
            (by rw [← same]; exact located.entry.invariant.state.localBlock lookup))).agrees
          _ rfl)
  obtain ⟨child⟩ :=
    nextRecursive.elim_entryPremise premises edge.child childTied childTyped trivial
      (rootExtension.trans edge.outcome.allocationExtension) childFrame nextExecution
  obtain ⟨statementPrefix⟩ :=
    edge.outcome.statementPrefix lowered.function executionContinuation
      (child.simulation.clightStatements ++ [])
      (fun statements =>
        Clight.Statement.sourceSeq_append_ne_skip_of_right statements _
          (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child))
  have targetPrefix := statementPrefix.execution
  rw [← List.append_assoc] at targetPrefix
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      edge.outcome.emission statementPrefix.lowering valueStep
      child.simulation targetPrefix
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
**A reference constructor `let` at the memory-reading invariant.** A `let x := ctor info
arguments` of a constructor with at least one field (`reference`) extends a recursive simulation
of its continuation `next` at the root frame `⟨reserved, rootMemory, returnType⟩`, no source
invariant and the entry premise `MpzTied ghost entry` of a ghost with the frame law, at every
result relation, to the `let`, for every runtime that includes the constructor layer
(`includes`). The step is the one of `referenceConstructorLetFramedRecursive`: `lean_alloc_ctor`,
the store into the destination local and the `lean_ctor_set` stores into the new object block;
these keep the block of every allocated source address, which is valid, below the target frontier
and no local block, and the new source object holds a constructor payload, so the tie carries
(`MpzTied.allocateConstructor`).
-/
theorem referenceConstructorLet_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (LeanCodegen.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
        [MpzTied ghost entry]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      [] none [MpzTied ghost entry] := by
  have runtime_eq := ConstructorRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  exact
    referenceConstructorLet_mpzTied_extend (certified := certified) framed
      ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader valueShape reference
      nextRecursive

end LocatedRecursiveWith

namespace CalleeBodyReadyWith

/--
**The framed simulation of a certified body under the memory-reading invariant.** For every
certified body (`CalleeBodyReadyWith … false [] cells`: no nonpersistent increment, no ground read,
and once reads of the table `cells`) that passes `ContractLine.check excluded checked` for some
lists `checked` and `excluded` (`[]` included), every ghost `ghost` with the frame law
(`MpzGhost.Framed`) and every entry world `entry`: `LocatedRecursiveWith` at the root frame of
`FramedLocatedRecursive`, no source invariant, the entry premise `MpzTied ghost entry` and the
result relation `ResultRelationAt (MpzTied ghost entry)` (the returned world is still tied: the
release of the local blocks at the `return` keeps the tie by `MpzTied.freeList`), under every call
relation `R` contained in the closed calls of `P` whose typed calls refine under `MpzTied ghost
entry` (`CallsRefineAt`). The calls of a declaration of `P` (by `refined`, with the result type of
the called declaration, `CallResultType.of_checkModule`) and the extern calls are
`LocatedRecursiveWith.callLetAt_of_lowering` at `MpzTied ghost entry`: the argument setup keeps
every existing block (`MpzTied.of_preservesExistingBlocks`) and the store of the result assigns a
local block (`MpzTied.write_of_assignLocation`); these cases do not use the names of
`ContractLine.checkValue`, so `Int.ofNat` and the declarations of `P` may be called when `checked`
does not list them (the module route checks its bodies at `checked := []`). The other `let`s of the
line keep the source heap and assign the destination local after a call that keeps every existing
block, so they keep the tie by the same two lemmas; the arms of an `if` start at the entry of the
`cases` block. A once read of an entry `(c, type, slot, cell)` of `cells` is the warm path of the
once function (`LocatedRecursiveWith.onceReadLet_entryPremise` at `MpzTied ghost entry`: the call
keeps every existing block and the store assigns a local block, so the same two lemmas keep the
tie), from the premises of `CalleeBodyReadyWith.framedLocatedRecursive`: the value of `c` has the
type `type` (`valueTyped`), its cell is filled with it at the root (`filled`) and every call of `c`
under `R` keeps the state and returns it (`onceReads`); a persistent increment keeps the world, the
state and the memory (`LocatedRecursiveWith.persistentInc_entryPremise`); a reference constructor
keeps the block of every allocated source address and allocates no MPZ object
(`LocatedRecursiveWith.referenceConstructorLet_mpzTied`). `IntOfNat.callsRefineAt_prim` is an
instance of the call premise, `MpzGhost.withWord_framed` of the frame law and
`MpzGhost.withWord_mpzTied` of the entry premise.
-/
theorem framedLocatedRecursive_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (LeanCodegen.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := LeanCodegen.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (refined : CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions R)
    {code : Code .impure}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false [] cells code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.check excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model { primitives with call := R })}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (MpzTied ghost entry) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [MpzTied ghost entry] := by
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      exact LocatedRecursiveWith.returnLocal_at (fvarId := fvarId)
        (fun _ _ _ _ avoids freedEquation tied =>
          tied.freeList framed avoids (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation)
        returnsReady.returned
  | unreachable type header =>
      exact LocatedRecursiveWith.unreachable_at (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.boxedScalarLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration)
            ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
            literalRefinement (.of_erased valueShape) (by decide) objectType located typed
            execution fun edge _ childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                ((tied.of_preservesExistingBlocks framed located.entry.invariant.state.runtime
                    edge.execution.targetExecution.allocationExtension
                    edge.execution.targetExecution.callPreservation).write_of_assignLocation
                  framed edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                childTyped trivial
                (rootExtension.trans edge.execution.targetExecution.allocationExtension)
                ((preserved.existing premises
                    edge.execution.targetExecution.callPreservation).assignLocation
                  premises edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                nextExecution
  | scalarConstructor _ _ valueShape scalar =>
      simp [ContractLine.check, ContractLine.checkValue, valueShape, scalar.1, scalar.2.1,
        scalar.2.2] at line
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.naturalLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration)
            ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
            literalRefinement valueShape range objectType located typed execution
            fun edge _ childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                ((tied.of_preservesExistingBlocks framed located.entry.invariant.state.runtime
                    edge.execution.targetExecution.allocationExtension
                    edge.execution.targetExecution.callPreservation).write_of_assignLocation
                  framed edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                childTyped trivial
                (rootExtension.trans edge.execution.targetExecution.allocationExtension)
                ((preserved.existing premises
                    edge.execution.targetExecution.callPreservation).assignLocation
                  premises edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                nextExecution
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.scalarLiteralLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
            valueShape scalarLiteral located typed execution
            fun edge _ childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (tied.write_of_assignLocation framed edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                childTyped trivial rootExtension
                (preserved.assignLocation premises
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                nextExecution
  | box _ _ _ _ valueShape =>
      simp [ContractLine.check, ContractLine.checkValue, valueShape] at line
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.referenceConstructorLet_mpzTied (certified := certified)
        (functionDeclaration := callee.declaration) framed includes checkedProgramInput
        directContext_eq callee.functionNames setterHeader valueShape reference
        (nextRecursive line.2 returnsReady.letDecl_next)
  | @constructorSetters declaration next _ _ includes _ setterHeader _ _ valueShape reference _
      nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      have strip_eq : ScalarSetChain.strip declaration.fvarId next = next :=
        ContractLine.strip_of_check line.2
      rw [strip_eq] at nextRecursive
      exact LocatedRecursiveWith.referenceConstructorLet_mpzTied (certified := certified)
        (functionDeclaration := callee.declaration) framed includes checkedProgramInput
        directContext_eq callee.functionNames setterHeader valueShape reference
        (nextRecursive line.2 returnsReady.letDecl_next)
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      subst projectionIds_eq
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.projectionLetSimulation
            (primitives := { primitives with call := R }) certificate composites_eq
            callee.functionNames compatibility valueShape objectType located typed execution
            fun outcome _ _ _ preservation childLocated childTyped nextExecution =>
              next.elim_entryPremise premises childLocated
                ((tied.of_preservesExistingBlocks framed located.entry.invariant.state.runtime
                    outcome.allocationExtension preservation).write_of_assignLocation
                  framed childLocated.entry.invariant.state outcome.destinationLookup
                  outcome.assignment)
                childTyped trivial (rootExtension.trans outcome.allocationExtension)
                ((preserved.existing premises preservation).assignLocation
                  (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
                  outcome.assignment)
                nextExecution
  | unboxUInt32 _ _ _ valueShape =>
      simp [ContractLine.check, ContractLine.checkValue, valueShape] at line
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      exact
        LocatedRecursiveWith.callLetAt_of_lowering (invariant := none) refined
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            tied.of_preservesExistingBlocks framed relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            tied.write_of_assignLocation framed outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toCallLetTarget notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          trivial (nextRecursive line.2 returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      simp only [ContractLine.check, ContractLine.checkValue, call.value_eq, Bool.and_eq_true,
        Bool.not_eq_true'] at line
      exact
        LocatedRecursiveWith.callLetAt_of_lowering (invariant := none) refined
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            tied.of_preservesExistingBlocks framed relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            tied.write_of_assignLocation framed outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toCallLetTarget notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called))
          trivial (nextRecursive line.2 returnsReady.letDecl_next)
  | persistentInc _ nextRecursive =>
      simp only [ContractLine.check, Bool.true_and] at line
      exact LocatedRecursiveWith.persistentInc_entryPremise
        (nextRecursive line returnsReady.increment_next)
  | persistentDec => simp [ContractLine.check] at line
  | scalarIf discriminantType route armsReady armsRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution => by
          obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
          exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType
            (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
            located typed execution fun alternative member _ armLocated armExecution =>
              (armsRecursive alternative member
                  (ContractLine.check_of_checkAlternativeList line.2 alternative member)
                  (returnsReady.alternative member)).elim_entryPremise premises armLocated tied
                typed trivial rootExtension preserved armExecution
  | scalarSwitch route =>
      simp [ContractLine.check, route] at line
  | inc counted_eq => exact absurd counted_eq Bool.false_ne_true
  | pap counted_eq => exact absurd counted_eq Bool.false_ne_true
  | groundRead member => cases member
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      simp only [ContractLine.check, Bool.and_eq_true] at line
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedRecursiveWith.onceReadLet_entryPremise (invariant := none)
        (premise := MpzTied _ _) valueShape (valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
        (onceReads _ member) trivial
        (fun _ _ _ _ _ relation extension preservation tied =>
          MpzTied.of_preservesExistingBlocks framed relation.runtime tied extension preservation)
        (fun _ _ _ _ _ outcome tied =>
          MpzTied.write_of_assignLocation framed outcome.finalRelation outcome.destinationLookup
            outcome.assignment tied)
        (nextRecursive line.2 returnsReady.letDecl_next)

end CalleeBodyReadyWith

namespace CalleeBodyReady

/-- `CalleeBodyReadyWith.framedLocatedRecursive_mpzTied` at the bodies with no once read
(`CalleeBodyReady`, the table of cells `[]`). -/
theorem framedLocatedRecursive_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (LeanCodegen.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := LeanCodegen.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (refined : CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions R)
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code)
    {excluded : List Name} (line : ContractLine.check excluded P code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model { primitives with call := R })} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (MpzTied ghost entry) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [MpzTied ghost entry] :=
  CalleeBodyReadyWith.framedLocatedRecursive_mpzTied checkedProgramInput baseContext_eq closed
    framed refined ready line returnsReady (value := fun _ => .erased)
    (fun _ member => nomatch member) (fun member => nomatch member)
    (fun _ member => nomatch member)

end CalleeBodyReady

/--
**The internal call of a generated function under a predicate of the memory, from the caller
worlds of a premise.**

`GeneratedCallee.callRun_kept` at `kept := reserved` with the entry premise `premise` in place of a
source invariant, from every caller world of `good` whose reserved blocks, world and memory satisfy
`warm`: when the body `callee.code` has a located recursive simulation called with `stop` at the
entry premise `premise` and the result relation `ResultRelationAt premise`, at the roots of every
caller world of `good` and `warm`, when `premise` holds at the entry of the callee after every
world extension and memory change that keeps every existing block of a caller world of `good`
(`entryPremise`), and `premise` at the final world, state and memory of the body gives `good` at
`Source.Model.leave state bodyState` (`finalGood`), the call of `callee.lowered.function` from a
caller world of `good` and `warm` in `AllocationStateRelation` with `state`, whose reserved blocks
are valid, on arguments related to `arguments` and cast to the parameter types, takes Clight steps
to the return to the caller with a result related to `result`, of the generated type
`callee.declaration.type`, in a world that extends the caller's, a memory that preserves its
reserved blocks, and a final world and memory in `AllocationStateRelation` with
`Source.Model.leave state bodyState` that satisfy `good`. `ClightCallRunAt.of_locatedRecursive` is
it at `warm := fun _ _ _ => True`; the contract route with once reads takes the premise that the
once cells are warm at the reserved blocks (`OnceStatics.Warm`) as `warm`
(`Closing.Input.CalleeEntryReady.contractOnceCallRefines_linked`).
-/
theorem ClightCallRunAt.of_locatedRecursive_warm
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : LeanCodegen.Runtime.Primitives}
    {good premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {arguments : List LeanCodegen.Runtime.Value}
    {state entryState bodyState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        good allocation state memory → warm reserved allocation memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) none program
            runtime primitives projectionIds callee.directContext callee.lowered .stop .stop
            entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code [] none [premise])
    (bound :
      bindParams (LeanCodegen.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → premise laterAllocation entryState laterMemory)
    (execution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalGood :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          good allocation (Source.Model.leave state bodyState) memory) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      good allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      warm reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        good finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  obtain ⟨entryLocals, entryTemps, entryMemory, entryAllocation, entry, preservation, fresh,
      entryExtension, ⟨root⟩⟩ :=
    callee.locatedRoot bound relation related casted
  obtain ⟨certificate⟩ :=
    root.body_of_located callee.joinPoints fun located =>
      (recursive reserved allocation memory holds warmed entryLocals
        ⟨allocator program runtime, _, _, entryTemps, entryMemory, entry⟩
        entryAllocation entryExtension).elim_entryPremise
        ⟨reservedValid,
          relation.avoidsReserved_of_extends reservedValid entryExtension,
          by
            rw [relation.targetNext_eq]
            exact BlockEmbedding.Extends.targetBound entryExtension,
          fun lookup isReserved =>
            Nat.lt_irrefl _
              (Nat.lt_of_lt_of_le (reservedValid _ isReserved) (fresh ⟨_, _, lookup⟩))⟩
        located (entryPremise relation holds entryExtension preservation) typed trivial
        (BlockAllocation.Extends.refl _)
        (preservation.preservesReservedBlocks reservedValid)
        execution
  obtain ⟨traces, steps⟩ := certificate.internalExecution callee.outerEmpty entry
  have resultRelated := certificate.resultRelated
  generalize certificate.recursive.simulation.targetState = target at steps resultRelated
  cases target with
  | returning resultValue returnContinuation finalMemory =>
      obtain ⟨⟨⟨continuation_eq, -⟩, returned⟩, frame, typed⟩ := resultRelated
      simp only [ClightSemantics.Continuation.callContinuation] at continuation_eq
      subst continuation_eq
      obtain ⟨finalAllocation, extension, final, valueRelated, finalPremise⟩ :=
        returned _ _ _ _ _ rfl rfl
      have callerExtension : allocation.Extends finalAllocation := entryExtension.trans extension
      exact
        ⟨resultValue, finalMemory, finalAllocation, _,
          steps.callReturn (some temporary) caller callerLocals callerTemps continuation,
          callerExtension, frame _ _ _ rfl,
          AllocationStateRelation.leave
            { final with
              avoidsReserved := relation.avoidsReserved_of_extends reservedValid callerExtension }
            state,
          finalGood finalPremise, valueRelated, typed _ _ rfl⟩
  | _ =>
      obtain ⟨⟨impossible, -⟩, -⟩ := resultRelated
      cases impossible

/--
**The internal call of a generated function under a predicate of the memory.**

`GeneratedCallee.callRun_kept` at `kept := reserved` with the entry premise `premise` in place of a
source invariant: when the body `callee.code` has a located recursive simulation called with `stop`
at the entry premise `premise` and the result relation `ResultRelationAt premise`, at the roots of
every caller world of `good`, when `premise` holds at the entry of the callee after every world
extension and memory change that keeps every existing block of a caller world of `good`
(`entryPremise`), and `premise` at the final world, state and memory of the body gives `good` at
`Source.Model.leave state bodyState` (`finalGood`), the call of `callee.lowered.function` has a
`ClightCallRunAt good` from `state` to `Source.Model.leave state bodyState` with `result`, of the
generated type `callee.declaration.type`. `CalleeBodyReady.framedLocatedRecursive_mpzTied` is an
instance of the body premise at `good := premise := MpzTied ghost entry`
(`Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied`). It is
`ClightCallRunAt.of_locatedRecursive_warm` at `warm := fun _ _ _ => True`.
-/
theorem ClightCallRunAt.of_locatedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : LeanCodegen.Runtime.Primitives}
    {good premise : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {arguments : List LeanCodegen.Runtime.Value}
    {state entryState bodyState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        good allocation state memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) none program
            runtime primitives projectionIds callee.directContext callee.lowered .stop .stop
            entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code [] none [premise])
    (bound :
      bindParams (LeanCodegen.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → premise laterAllocation entryState laterMemory)
    (execution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalGood :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          good allocation (Source.Model.leave state bodyState) memory) :
    ClightCallRunAt good program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid related casted =>
    ClightCallRunAt.of_locatedRecursive_warm (warm := fun _ _ _ => True) callee
      (fun reserved allocation memory holds _ => recursive reserved allocation memory holds)
      bound typed entryPremise execution finalGood reserved allocation memory argumentValues
      caller callerLocals callerTemps continuation temporary relation holds reservedValid trivial
      related casted

/--
**The bodies of a module refine under the memory-reading invariant.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of
whose declarations is a `ReadyCallee` of the function map `functions` over the primitives
`primitives` (`callees`) and has a body that passes `ContractLine.check excluded checked` for some
lists `checked` and `excluded` (`lines`; the module route checks at `checked := []`, so that a body
may call a declaration of `P`), a ghost `ghost` with the frame law (`MpzGhost.Framed`) and an entry
world `entry`, the bodies of `P` refine under `MpzTied ghost entry` (`BodiesRefineAt`). The body
simulation is `CalleeBodyReadyWith.framedLocatedRecursive_mpzTied` at no once cell, whose calls of
a declaration of `P` run by the calls of the relation `R` that refine under
`MpzTied ghost entry`; the call is `ClightCallRunAt.of_locatedRecursive`: the entry of the callee
keeps every existing block (`MpzTied.of_preservesExistingBlocks`) and the source heap
(`bindParams`), and the return leaves the heap of the body. The module of one declaration is
`Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied`.
-/
theorem ReadyCallee.bodiesRefineAt_mpzTied
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation} :
    BodiesRefineAt (MpzTied ghost entry) program runtime projectionIds P primitives functions := by
  intro R closed refined d member code value function mapped arguments state boundState result
    bodyState typed bound execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have boundHeap : boundState.heap = state.heap :=
    (LeanCodegen.Runtime.State.heap_next_of_bindParams bound).1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.framedLocatedRecursive_mpzTied checkedProgramInput baseContext_eq
          closed framed refined ready (lines _ member _ callee.value) callee.returnTypesReady
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell))
      ((Source.bindParams_withCall (rt := LeanCodegen.Runtime.model primitives) R _ _ _).trans
        bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ relation tied extension preserved => by
        obtain ⟨entryExtension, ties⟩ :=
          tied.of_preservesExistingBlocks framed relation extension preserved
        exact ⟨entryExtension, boundHeap ▸ ties⟩)
      execution fun _ _ tied => tied

/--
**The members of a module run under the memory-reading invariant with the calls of the module
closed.**

Under the premises of `ReadyCallee.bodiesRefineAt_mpzTied` over the primitives with the partial
applications at the arities of `P`, when the typed calls of the primitives refine under
`MpzTied ghost entry` (`primitiveRuns`), every terminating run of the body `code` of a declaration
`d` of `P` in the model of `primitives.closeCalls P`, entered with arguments of the parameter types
of `d`, bound in the frame `Source.Model.enter state`, is a `ClightCallRunAt (MpzTied ghost entry)`
of the function that `functions` maps the name of `d` to, from `state` to
`Source.Model.leave state bodyState`, with a result of the generated type of the result type of
`d`. The calls of the module are closed by `callsRefineAt_closeCalls` at the bodies of
`ReadyCallee.bodiesRefineAt_mpzTied`.
-/
theorem ReadyCallee.closedCallRunAt_mpzTied
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (primitiveRuns :
      CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions
        primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      bindParams (LeanCodegen.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (LeanCodegen.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result := by
  have bodies :=
    ReadyCallee.bodiesRefineAt_mpzTied checkedProgramInput callees lines framed (entry := entry)
  intro arguments state entryState result bodyState typed bound execution
  exact bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call)
    (callsRefineAt_closeCalls primitiveRuns bodies) d member code value function mapped arguments
    state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := LeanCodegen.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (primitives.closeCalls P).call _ _ _).symm.trans bound)
    execution

end LeanCodegen.CompCert.V318.Concrete.Runtime
