/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.Increment
import CertiLean.Runtime.Contract.Route
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Simulation.Concrete.Heap.CountedRelease
import CertiLean.Simulation.Concrete.Heap.DecrementMpz
import CertiLean.Simulation.Concrete.Call.OrdinaryWarm

/-!
# The bodies of the contract route with count steps

`ContractLine.check` (Runtime/Contract/Route.lean) takes the bodies of the contract route at
`counted = false`: its only count step is a persistent increment, which has no C statement.
This module extends the contract route to bodies with nonpersistent increments, which run with
the counts (`CountsReady 0`) next to the memory-reading invariant `good` of the route (for
instance the tie `MpzTied ghost entry`, Runtime/Contract/Increment.lean):

* `WithCounts headroom good`: `CountsReady headroom` and `good` at once;
* `TieKeeps.preserveCounts`, `TieKeeps.writeCounts` and
  `TieKeeps.freeListCounts`: the laws `preserve`, `write` and `freeList` of `TieKeeps` hold for
  `WithCounts headroom good` when they hold for `good` (the law `allocateConstructor` does not:
  the count word of a new object is written after the allocation; a constructor runs the counted
  step `countedReferenceConstructorLetRecursiveWith` with `good` as its further entry premise);
* `LocatedRecursiveWith.counted_of_withCounts` and `LocatedRecursiveWith.withCounts_of_counted`:
  a simulation at the invariant `invariant` and the one entry premise `WithCounts headroom good`
  is one at the three entry premises `CountsReady headroom`, `InvariantHolds invariant` and `good`
  of the counted steps, and back, at every generated return type of the root frame;
* `ContractLine.checkCountedWith drops`: the test of the bodies of the route. It is
  `ContractLine.check` with every `inc`, persistent or not, every scalar setter (`sset`, `uset`)
  and, when `drops` is `true`, every checked decrement `dec x 1 true false` of one reference;
  `ContractLine.checkCounted` is its instance at `drops = false`;
* `ContractLine.countedLets`: the `let` declarations of a body of the route, in the arms of its
  `cases` blocks too;
* `CalleeBodyReadyWith.countedFramedLocatedRecursiveOnExacts`: the next result, with the calls of
  the table of the exported `Nat` runtime functions (`NatCallsRefineAt`) and of the exact quotients
  (`TableCallsRefineAt Source.Model.ExactOp.table`), on the states of an invariant `invariant` of
  the source states that every `let` of the body keeps (`LetPreservesWith`) and every
  nonpersistent increment and scalar store keeps, for the bodies
  certified at every `drops`; at `drops = true` every checked decrement of the body
  (`countedDecIds`) is `LocatedEntryRelation.countedCheckedDecMpzRecursiveWith` under its
  premises `decs` (a ghost tie of `good`, the laws of a decrement and a release, an `mpz`
  payload and the invariant kept); `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` is its
  instance at the closed calls with the `Array` calls alone;
* `CalleeBodyReadyWith.countedFramedLocatedRecursive_at`: every body certified at
  `counted = true` (`CalleeBodyReadyWith … true … false`) that passes `ContractLine.checkCounted`
  has a framed simulation at the entry premise `WithCounts 0 good` and the result relation
  `ResultRelationAt (WithCounts 0 good)`, for every `good` with the laws of `TieKeeps` that
  every nonpersistent increment keeps (`KeepsIncrementZero`), and a scalar store into an object
  (`KeepsReplaceStore`) and target activity that keeps every block (`KeepsPreserveTarget`) keep,
  whose typed calls refine under `WithCounts 0 good`. The increments are
  `countedIncRecursiveWith_zero`, the constructors of a heap object
  `countedReferenceConstructorLetRecursiveWith`, followed by their front chain of scalar setters
  (`ScalarSetChain.countedRecursiveWith`), the erased values and the constructors without fields
  `countedBoxedScalarLetRecursiveWith`; every other step is the step of
  `framedLocatedRecursive_at` at `WithCounts 0 good`.

All results are operational refinement statements (claim level (1)) for every program.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

mutual

/-- Whether a body is made of `let`s whose values pass `ContractLine.checkValue excluded P`,
increments (persistent or not, of any count), scalar setters (`sset`, `uset`), `cases`
whose arms pass the test, `return`s and
`unreachable`s, and, when `drops` is `true`, checked decrements `dec x 1 true false` of one
reference. -/
def ContractLine.checkCountedWith (drops : Bool) (excluded : List Name) (P : List (Decl .impure)) :
    Code .impure → Bool
  | .return _ | .unreach _ => true
  | .let declaration next =>
      ContractLine.checkValue excluded P declaration.value &&
        ContractLine.checkCountedWith drops excluded P next
  | .inc _ _ _ _ next _ => ContractLine.checkCountedWith drops excluded P next
  | .sset _ _ _ _ _ next _ => ContractLine.checkCountedWith drops excluded P next
  | .uset _ _ _ next _ => ContractLine.checkCountedWith drops excluded P next
  | .dec _ count check persistent objects next _ =>
      (drops && (count == 1 && check && !persistent && objects.isNone)) &&
        ContractLine.checkCountedWith drops excluded P next
  | .cases (.mk _ _ _ ⟨alternatives⟩) =>
      ContractLine.checkCountedWithAlternativeList drops excluded P alternatives
  | _ => false

/-- Whether the arm of every alternative of a list passes `ContractLine.checkCountedWith drops`. -/
def ContractLine.checkCountedWithAlternativeList (drops : Bool) (excluded : List Name)
    (P : List (Decl .impure)) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      ContractLine.checkCountedWithAlternative drops excluded P alternative &&
        ContractLine.checkCountedWithAlternativeList drops excluded P alternatives

/-- Whether the arm of an alternative passes `ContractLine.checkCountedWith drops`. -/
def ContractLine.checkCountedWithAlternative (drops : Bool) (excluded : List Name)
    (P : List (Decl .impure)) :
    Alt .impure → Bool
  | .alt _ _ code _ => ContractLine.checkCountedWith drops excluded P code
  | .ctorAlt _ code _ => ContractLine.checkCountedWith drops excluded P code
  | .default code => ContractLine.checkCountedWith drops excluded P code

end

/-- Whether a body passes `ContractLine.checkCountedWith false`: the test of the bodies of the
route without decrements. -/
def ContractLine.checkCounted (excluded : List Name) (P : List (Decl .impure))
    (code : Code .impure) : Bool :=
  ContractLine.checkCountedWith false excluded P code

/-- The arm of every alternative of a list that passes
`ContractLine.checkCountedWithAlternativeList drops` passes
`ContractLine.checkCountedWith drops`. -/
theorem ContractLine.checkCountedWith_of_alternativeList {drops : Bool} {excluded : List Name}
    {P : List (Decl .impure)} :
    ∀ {alternatives : List (Alt .impure)},
      ContractLine.checkCountedWithAlternativeList drops excluded P alternatives = true →
        ∀ alternative ∈ alternatives,
          ContractLine.checkCountedWith drops excluded P alternative.getCode = true
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [ContractLine.checkCountedWithAlternativeList, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · cases alternative <;> exact checked.1
      · exact ContractLine.checkCountedWith_of_alternativeList checked.2 alternative member

/-- The code after the front chain of scalar setters on `target` of a body that passes
`ContractLine.checkCountedWith drops` passes it too (`ScalarSetChain.strip`). -/
theorem ContractLine.checkCountedWith_strip {drops : Bool} {excluded : List Name}
    {P : List (Decl .impure)}
    (target : FVarId) :
    ∀ {code : Code .impure}, ContractLine.checkCountedWith drops excluded P code = true →
      ContractLine.checkCountedWith drops excluded P (ScalarSetChain.strip target code) = true
  | .sset _ _ _ _ _ next _, checked => by
      simp only [ScalarSetChain.strip]
      split
      · exact ContractLine.checkCountedWith_strip target (code := next) checked
      · exact checked
  | .uset _ _ _ next _, checked => by
      simp only [ScalarSetChain.strip]
      split
      · exact ContractLine.checkCountedWith_strip target (code := next) checked
      · exact checked
  | .let .., checked | .fun .., checked | .jp .., checked | .jmp .., checked
  | .cases .., checked | .return .., checked | .unreach .., checked | .oset .., checked
  | .setTag .., checked | .inc .., checked | .dec .., checked | .del .., checked => checked

mutual

/-- The `let` declarations of a body of the contract route with count steps, in order: those of
its straight line of `let`s, increments and scalar setters, and those of the arms of its `cases`
blocks. -/
def ContractLine.countedLets : Code .impure → List (LetDecl .impure)
  | .let declaration next => declaration :: ContractLine.countedLets next
  | .inc _ _ _ _ next _ => ContractLine.countedLets next
  | .sset _ _ _ _ _ next _ => ContractLine.countedLets next
  | .uset _ _ _ next _ => ContractLine.countedLets next
  | .dec _ _ _ _ _ next _ => ContractLine.countedLets next
  | .cases (.mk _ _ _ ⟨alternatives⟩) => ContractLine.countedLetsAlternativeList alternatives
  | _ => []

/-- The `let` declarations of the arms of a list of alternatives (`ContractLine.countedLets`). -/
def ContractLine.countedLetsAlternativeList : List (Alt .impure) → List (LetDecl .impure)
  | [] => []
  | alternative :: alternatives =>
      ContractLine.countedLetsAlternative alternative ++
        ContractLine.countedLetsAlternativeList alternatives

/-- The `let` declarations of the arm of an alternative (`ContractLine.countedLets`). -/
def ContractLine.countedLetsAlternative : Alt .impure → List (LetDecl .impure)
  | .alt _ _ code _ => ContractLine.countedLets code
  | .ctorAlt _ code _ => ContractLine.countedLets code
  | .default code => ContractLine.countedLets code

end

/-- A property of every `let` declaration of a body `let declaration; next` holds at
`declaration` and at every `let` declaration of `next`. -/
theorem ContractLine.countedLets_let {property : LetDecl .impure → Prop}
    {declaration : LetDecl .impure} {next : Code .impure}
    (lets : ∀ letDeclaration ∈ ContractLine.countedLets (.let declaration next),
      property letDeclaration) :
    property declaration ∧
      ∀ letDeclaration ∈ ContractLine.countedLets next, property letDeclaration :=
  ⟨lets declaration (by simp [ContractLine.countedLets]),
    fun letDeclaration member => lets letDeclaration (by simp [ContractLine.countedLets, member])⟩

/-- Every `let` declaration of the arm of an alternative of a list is one of the list
(`ContractLine.countedLetsAlternativeList`). -/
theorem ContractLine.countedLets_of_mem_alternatives :
    ∀ {alternatives : List (Alt .impure)} {alternative : Alt .impure}
      {letDeclaration : LetDecl .impure},
      alternative ∈ alternatives →
        letDeclaration ∈ ContractLine.countedLets alternative.getCode →
          letDeclaration ∈ ContractLine.countedLetsAlternativeList alternatives
  | [], _, _, member, _ => nomatch member
  | head :: tail, alternative, _, member, found => by
      simp only [ContractLine.countedLetsAlternativeList, List.mem_append]
      rcases List.mem_cons.1 member with rfl | member
      · left
        cases alternative <;> exact found
      · exact Or.inr (ContractLine.countedLets_of_mem_alternatives member found)

/-- The front chain of scalar setters on `target` of a body has no `let` declaration
(`ScalarSetChain.strip`). -/
theorem ContractLine.countedLets_strip (target : FVarId) :
    ∀ code : Code .impure,
      ContractLine.countedLets (ScalarSetChain.strip target code) =
        ContractLine.countedLets code
  | .sset _ _ _ _ _ next _ => by
      simp only [ScalarSetChain.strip]
      split
      · exact ContractLine.countedLets_strip target next
      · rfl
  | .uset _ _ _ next _ => by
      simp only [ScalarSetChain.strip]
      split
      · exact ContractLine.countedLets_strip target next
      · rfl
  | .let .. | .fun .. | .jp .. | .jmp .. | .cases .. | .return .. | .unreach .. | .oset ..
  | .setTag .. | .inc .. | .dec .. | .del .. => rfl

section CountedRoute

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- `WithCounts headroom good`: `CountsReady headroom` and `good` at the same world, source state
and memory. -/
abbrev WithCounts (headroom : Nat)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  fun allocation state memory =>
    CountsReady headroom allocation state memory ∧ good allocation state memory

/-- The law `preserve` of `TieKeeps` for `WithCounts headroom good`: a step that keeps the source
state and every existing block keeps the counts (`CountsReady.preserveTarget`) and `good`. -/
theorem TieKeeps.preserveCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) {headroom : Nat} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State}
    (both : WithCounts headroom good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    WithCounts headroom good laterAllocation state laterMemory :=
  ⟨both.1.preserveTarget relation extension preserved,
    keeps.preserve both.2 relation extension preserved⟩

/-- The law `write` of `TieKeeps` for `WithCounts headroom good`: the write of a source local
keeps the heap, and the assignment of a local block keeps the block of every heap object, which
is no local block (`AllocationStateRelation.heapBlock_not_reserved`), with its count word and
its access rights (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem TieKeeps.writeCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) {headroom : Nat}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory laterMemory : Memory.State} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value} {identifier : Clight.Ident} {block : Block}
    {localType assignedType : Clight.CType} {offset : Offset} {bitfield : Bitfield}
    {assigned : Value}
    (both : WithCounts headroom good allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation projectionIds composites locals allocation
        (state.write fvarId value) laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield
        assigned = some laterMemory) :
    WithCounts headroom good allocation (state.write fvarId value) laterMemory := by
  refine ⟨fun address object found => ?_, keeps.write both.2 laterRelation lookup assignment⟩
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := both.1 address object found
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved found
      (by rw [equal]; exact laterRelation.localBlock lookup)
  have agreement := Memory.assignLocation_agreesAt_of_ne different assignment
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess .int32 0 .writable]
    exact writable

/-- The law `freeList` of `TieKeeps` for `WithCounts headroom good`: the release of blocks of
`reserved`, which the world avoids, keeps the block of every heap object with its count word and
its access rights (`Memory.State.freeList_agreesAt_of_blocks_ne`). -/
theorem TieKeeps.freeListCounts {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) {headroom : Nat} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {ranges : List (Block × Int × Int)}
    (both : WithCounts headroom good allocation state memory)
    (relation : AllocationStateRelation projectionIds reserved allocation state freed)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (freedEquation : memory.freeList ranges = some freed) :
    WithCounts headroom good allocation state freed := by
  refine ⟨fun address object found => ?_, keeps.freeList both.2 relation freedReserved
    freedEquation⟩
  obtain ⟨⟨rc, count, encodes⟩, fits, writable⟩ := both.1 address object found
  have agreement :=
    memory.freeList_agreesAt_of_blocks_ne (observedBlock := allocation.embedding.toBlock address)
      (fun range member equal =>
        relation.avoidsReserved address (relation.heapAddressBelow found)
          (by rw [equal]; exact freedReserved range member)) freedEquation
  refine ⟨⟨rc, ?_, encodes⟩, fits, ?_⟩
  · unfold DecRef.CountAt at count ⊢
    rw [← agreement.load]
    exact count
  · rw [← agreement.validAccess .int32 0 .writable]
    exact writable

namespace LocatedRecursiveWith

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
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
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- A simulation at the invariant `invariant` and the one entry premise `WithCounts headroom good`
is one without invariant at the entry premises `CountsReady headroom`, `InvariantHolds invariant`
and `good` of the counted steps, at the root frame of the same reserved blocks and root memory and
every generated return type (the root premises do not read it). -/
theorem counted_of_withCounts {invariant : Option (CertiLean.Runtime.State → Prop)}
    {returnType otherType : Expr}
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code [] none
        [WithCounts headroom good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, otherType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => InvariantHolds invariant sourceState,
          good]) := by
  rcases invariant with _ | invariant <;>
    intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
      allocation targetMemory sourceState located counts holds tied
  · exact recursive reservedValid rootAvoids rootBelow localsUnreserved located ⟨counts, tied⟩
  · exact fun typed =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located ⟨counts, tied⟩ typed
        holds

/-- A simulation without invariant at the entry premises `CountsReady headroom`,
`InvariantHolds invariant` and `good` of the counted steps is one at the invariant `invariant` and
the one entry premise `WithCounts headroom good`, at the root frame of the same reserved blocks and
root memory and every generated return type. -/
theorem withCounts_of_counted {invariant : Option (CertiLean.Runtime.State → Prop)}
    {returnType otherType : Expr}
    (recursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, otherType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => InvariantHolds invariant sourceState,
            good])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation code [] none
      [WithCounts headroom good] := by
  rcases invariant with _ | invariant <;>
    intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
      allocation targetMemory sourceState located both
  · exact recursive reservedValid rootAvoids rootBelow localsUnreserved located both.1 trivial
      both.2
  · exact fun typed holds =>
      recursive reservedValid rootAvoids rootBelow localsUnreserved located both.1 holds both.2
        typed

end LocatedRecursiveWith

/-- The calls of a `CallLetTarget` refine under `good` from the source states of the invariant
when the typed calls of the call relation refine under `good` from the calls of `pre`
(`CallsRefineOn`) and `pre` holds of the target's name, the values of its arguments and every
source state of the invariant (`callPre`). -/
theorem CallsRefineOn.callLetRefinesAt
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} {primitives : Runtime.Primitives}
    {invariant : Option (Runtime.State → Prop)}
    (refines : CallsRefineOn pre good program runtime projectionIds P functions primitives.call)
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (target : CallLetTarget program directContext caller functions declaration)
    (callPre :
      ∀ ⦃sourceState : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
        InvariantHolds invariant sourceState →
          EvalArgs (Runtime.model primitives) sourceState target.arguments.toList values →
            pre target.name values sourceState) :
    target.RefinesAt good runtime projectionIds P invariant primitives :=
  fun values state finalState result evaluated typed =>
    let ⟨reads, run⟩ :=
      refines target.name values state finalState result typed target.function
        target.functionLookup
    ⟨reads, fun holds => run (callPre holds evaluated)⟩

/-- Calls that refine under `good` from the calls of `pre` refine under `good` together with the
trivial predicate. -/
theorem CallsRefineOn.and_true
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefineOn pre good program runtime projectionIds P functions calls) :
    CallsRefineOn pre (fun allocation state memory => good allocation state memory ∧ True)
      program runtime projectionIds P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    let ⟨kept, run⟩ := refines name arguments state finalState result typed function mapped
    ⟨kept, fun called reserved allocation memory argumentValues caller callerLocals callerTemps
        continuation temporary relation holds valid related casted =>
      let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
          finalHolds, valueRelated, resultTyped⟩ :=
        run called reserved allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary relation holds.1 valid related casted
      ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        ⟨finalHolds, trivial⟩, valueRelated, resultTyped⟩⟩

namespace CalleeBodyReadyWith

/--
**The body simulation of the contract route with count steps, on the states of an invariant,
with the `Nat` calls.**

`CalleeBodyReadyWith.framedLocatedRecursive_at` at the bodies certified at `counted = true` and
any `drops` that pass `ContractLine.checkCountedWith drops`: their count steps are nonpersistent
increments and, at `drops = true`, checked decrements of one reference of an `mpz` payload
(`decs`), and every call refines under `WithCounts 0 good`, also, at a name that no declaration
of `checked` has, from the arguments that the C functions take (`entries`). For an invariant
`good` with the laws of the tie (`TieKeeps`), of an increment (`KeepsIncrementZero`), of a scalar store
(`KeepsReplaceStore`) and of target activity that keeps every block (`KeepsPreserveTarget`), the
body simulates under the one entry premise `WithCounts 0 good`: the counts of every heap object and
`good`. It does so on the states of every invariant `invariant` of the source states that every
`let` declaration of the body keeps (`LetPreservesWith`, `lets`) and every nonpersistent
increment (`incKeeps`), scalar store (`scalarKeeps`) and `size_t` store (`usizeKeeps`) of a source
state keeps; at `invariant = none` these premises hold
(`CalleeBodyReadyWith.countedFramedLocatedRecursive_at`). The increment is
`LocatedEntryRelation.countedIncRecursiveWith_zero`; a constructor of a
heap object is `LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith` followed by the
scalar setters on it (`ScalarSetChain.countedRecursiveWith`), an erased value or a constructor
without fields `LocatedEntryRelation.countedBoxedScalarLetRecursiveWith`; the other steps keep the
counts (`TieKeeps.preserveCounts`, `TieKeeps.writeCounts`, `TieKeeps.freeListCounts`). A call
also carries a frame condition `within` of the caller's frame that the calls refine under, beside
`WithCounts 0 good`: it holds at the entry of every callee (`withinEntry`), outlives an extension of
the memory that keeps the caller's blocks (`withinExisting`) and the assignment of the call's result
(`withinAssign`); at `within = fun _ _ _ => True` these premises hold. The calls run in the closed
calls over `primitives` with the `Array` calls, the `Nat` calls and the exact quotients, as in
`CalleeBodyReadyWith.framedLocatedRecursive_withinExacts`: a call of an operation of the table of
the exported `Nat` runtime functions refines under `WithCounts 0 good` (`NatCallsRefineAt`), a call
of an exact quotient refines under it at the present parameters (`TableCallsRefineAt
Source.Model.ExactOp.table`), and a call of a name of `functions` outside `P` is a call of
`primitives` with the `Array` calls (`rows`).
When `tails = true`, a self tail call (direct or buffered) is `GeneratedCallee.selfTailLetWith`
(`selfTailBufferedLetWith`) from the restarts of the self tail calls at `_start` at every
continuation under the entry premise `WithCounts 0 good` and the invariant at the call
(`invariantPremises invariant`, dropped again by `LocatedRecursiveWith.of_invariantPremises`), to
the result relation of the conclusion (`restarts`, `SelfTailRestartWith`), at the arguments of a
call whose values meet `pre` on every state of the invariant (`callsPre` at the self tail `let`,
`SelfTailSite.value_eq`); at `tails = false`
there is no self tail call and `restarts` holds by default; a restart under `WithCounts 0 good`
alone is one under both (`SelfTailRestartWith.append_entryPremises`).
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` is the instance at the closed calls with the
`Array` calls alone. It holds for every program.
-/
theorem countedFramedLocatedRecursiveOnExacts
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
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (exacts :
      TableCallsRefineAt Source.Model.ExactOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant { primitives with call := R } declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        (∃ ghost : MpzGhost,
          ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
            {memory : Memory.State},
            good allocation source memory → ghost.headed.Ties allocation source.heap memory) ∧
        KeepsDecrement good ∧ KeepsRelease good ∧
        (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
          {object : CertiLean.Runtime.HeapObject},
          InvariantHolds invariant source → source.read objectId = some (.heap address) →
            source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
          {check : Bool},
          InvariantHolds invariant source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              InvariantHolds invariant later)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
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
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          (∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                argumentArray.toList values →
                pre callee.directContext.currentFunction values source) →
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            ([WithCounts 0 good] ++ invariantPremises invariant)
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] := by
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
        (fun _ _ _ _ relation freedEquation tied =>
          keeps.freeListCounts tied relation
            (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation)
        returnsReady.returned
  | unreachable type header =>
      exact LocatedRecursiveWith.unreachable_at (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (.of_erased valueShape) (by decide) objectType
          (fact := InvariantHolds invariant) (nextFact := InvariantHolds invariant)
          (fun holds evaluation => lets.1.holds holds evaluation) (extra := good)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedBoxedScalarLetRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          (fact := InvariantHolds invariant) (nextFact := InvariantHolds invariant)
          (fun holds evaluation => lets.1.holds holds evaluation) (extra := good)
          (fun located edge holds =>
            keeps.write
              (keeps.preserve holds located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.naturalLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration)
            ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
            literalRefinement valueShape range objectType located typed execution
            fun edge evaluation childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (keeps.writeCounts
                  (keeps.preserveCounts tied located.entry.invariant.state.runtime
                    edge.execution.targetExecution.allocationExtension
                    edge.execution.targetExecution.callPreservation)
                  edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                childTyped (lets.1.holds holds evaluation)
                (rootExtension.trans edge.execution.targetExecution.allocationExtension)
                ((preserved.existing premises
                    edge.execution.targetExecution.callPreservation).assignLocation
                  premises edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                nextExecution
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.scalarLiteralLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
            valueShape scalarLiteral located typed execution
            fun edge evaluation childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (keeps.writeCounts tied edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                childTyped (lets.1.holds holds evaluation) rootExtension
                (preserved.assignLocation premises
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                nextExecution
  | @box _ _ sourceType _ includes scalarBoxHeader boxingRefinement littleEndian valueShape _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have tagged : taggedBoxType? sourceType = true := by
        simpa [ContractLine.checkValue, valueShape] using line.1
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.taggedBoxLet_at (certified := certified)
        (primitives := { primitives with call := R }) (good := WithCounts 0 good)
        (fun _ _ _ _ _ _ both relation extension preserved =>
          keeps.preserveCounts both relation extension preserved)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ both laterRelation lookup assignment =>
          keeps.writeCounts both laterRelation lookup assignment)
        includes scalarBoxHeader checkedProgramInput callee.functionNames
        ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape tagged lets.1 next
  | @constructor declaration _ info _ includes setterHeader valueShape reference _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds invariant)
          (nextFact := InvariantHolds invariant)
          (fun holds _ evaluation => lets.1.holds holds evaluation) (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact keeps.allocateConstructor holds relation extension
              fun address object found => (frames address object found).2)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | @constructorSetters declaration code info _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive (ContractLine.checkCountedWith_strip declaration.fvarId line.2)
        (by rw [ContractLine.countedLets_strip]; exact lets.2)
        (by rw [ContractLine.countedLets_strip]; exact callsPre.2)
        (by rw [countedDecIds_strip]; exact decs)
        ((ScalarSetChain.strip_chain declaration.fvarId code).codeReady_tail
          returnsReady.letDecl_next)
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference (by decide) (fact := InvariantHolds invariant)
          (nextFact := fun state =>
            InvariantHolds invariant state ∧ LocalCount declaration.fvarId 1 state)
          (fun holds _ evaluation =>
            ⟨lets.1.holds holds evaluation,
              LocalCount.constructorLet valueShape reference evaluation⟩)
          (extra := good)
          (fun allocated extension frames ⟨_, relation⟩ holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact keeps.allocateConstructor holds relation extension
              fun address object found => (frames address object found).2)
          (ScalarSetChain.countedRecursiveWith (primitives := { primitives with call := R })
            setterIncludes ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ setters
            littleEndian keepsStore keepsPreserve
            (fun holds set => ⟨scalarKeeps holds.1 set, holds.2.scalarSet set⟩)
            (fun holds set => ⟨usizeKeeps holds.1 set, holds.2.usizeSet set⟩)
            (fun holds => holds.2.countedAt) (ScalarSetChain.strip_chain declaration.fvarId code)
            (fun valid avoids below unreserved _ _ _ _ _ located counts holds =>
              LocatedRecursiveWith.counted_of_withCounts next valid avoids below unreserved
                located counts holds.1)))
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      subst projectionIds_eq
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      have next := nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution =>
          LocatedEntryRelation.projectionLetSimulation
            (primitives := { primitives with call := R }) certificate composites_eq
            callee.functionNames compatibility valueShape objectType located typed execution
            fun outcome _ _ evaluation preservation childLocated childTyped nextExecution =>
              next.elim_entryPremise premises childLocated
                (keeps.writeCounts
                  (keeps.preserveCounts tied located.entry.invariant.state.runtime
                    outcome.allocationExtension preservation)
                  childLocated.entry.invariant.state outcome.destinationLookup
                  outcome.assignment)
                childTyped (lets.1.holds holds evaluation)
                (rootExtension.trans outcome.allocationExtension)
                ((preserved.existing premises preservation).assignLocation
                  (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
                  outcome.assignment)
                nextExecution
  | unboxUInt32 _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | unboxNarrow _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        (LocatedRecursiveWith.callLetAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (refined.callLetRefinesAt call.toCallLetTarget
            (callsPre.1 _ _ call.toCallLetTarget.value_eq))
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          lets.1
          ((nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | rowCall call notTail outside variables resultTyped _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        (LocatedRecursiveWith.callLetAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (refined.callLetRefinesAt call.toCallLetTarget
            (callsPre.1 _ _ call.toCallLetTarget.value_eq))
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _ (rows call.functionLookup outside called))
          lets.1
          ((nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        (LocatedRecursiveWith.callLetAt_of_lowering
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget
          (refined.callLetRefinesAt call.toCallLetTarget
            (callsPre.1 _ _ call.toCallLetTarget.value_eq))
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern_withArrayCalls resultType externCalls
              (CallResultType.closedCall_of_checkExtern resultType
                (CallResultType.closedCall_of_checkExtern_table (T := Source.Model.ExactOp.table)
                  CallResultType.externType?_exactOp resultType (closed _ _ _ _ _ called))))
          lets.1
          ((nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | persistentInc _ nextRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact LocatedRecursiveWith.persistentInc_entryPremise
        (nextRecursive line lets callsPre decs returnsReady.increment_next)
  | persistentDec => simp [ContractLine.checkCountedWith] at line
  | scalarIf discriminantType route armsReady armsRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed holds rootExtension preserved execution => by
          obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
          exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType
            (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
            located typed execution fun alternative member _ armLocated armExecution =>
              (armsRecursive alternative member
                  (ContractLine.checkCountedWith_of_alternativeList line alternative
                    member)
                  (fun _ found =>
                    lets _ (ContractLine.countedLets_of_mem_alternatives member found))
                  (fun _ found =>
                    callsPre _ (ContractLine.countedLets_of_mem_alternatives member found))
                  (fun dropping _ found => decs dropping _ (mem_countedDecIdsList member found))
                  (returnsReady.alternative member)).elim_entryPremise premises armLocated tied
                typed holds rootExtension preserved armExecution
  | scalarSwitch route lookup byte armsReady armsRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      apply LocatedRecursiveWith.scalarSwitch_entryPremise route lookup byte
        (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
      intro alternative member armContinuation same
      have arm := armsRecursive alternative member (executionContinuation := armContinuation)
        (ContractLine.checkCountedWith_of_alternativeList line alternative member)
        (fun _ found => lets _ (ContractLine.countedLets_of_mem_alternatives member found))
        (fun _ found => callsPre _ (ContractLine.countedLets_of_mem_alternatives member found))
        (fun dropping _ found => decs dropping _ (mem_countedDecIdsList member found))
        (returnsReady.alternative member)
      rwa [same] at arm
  | inc _ includes header small _ nextRecursive =>
      simp only [ContractLine.checkCountedWith] at line
      have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
        rw [callee.context_eq, baseContext_eq]
        exact certified.clight.source.envelope.functionSection.directTarget_eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedIncRecursiveWith_zero (certified := certified) includes
          checkedProgramInput header directTarget callee.functionNames small
          (fact := InvariantHolds invariant) (nextFact := InvariantHolds invariant)
          (fun holds _ step => incKeeps holds step) keepsIncrement
          (LocatedRecursiveWith.counted_of_withCounts
            (nextRecursive line lets callsPre decs returnsReady.increment_next)))
  | pap _ _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact LocatedRecursiveWith.groundReadLet_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩)
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        placed (reads _ member) lets.1
        (fun _ _ _ _ _ _ _ execution relation tied =>
          keeps.writeCounts tied relation execution.destinationLookup execution.assignment)
        (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedRecursiveWith.onceReadLet_entryPremise (premise := WithCounts 0 good)
        valueShape (valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
        (onceReads _ member) lets.1
        (fun _ _ _ _ _ relation extension preservation tied =>
          keeps.preserveCounts tied relation.runtime extension preservation)
        (fun _ _ _ _ _ outcome tied =>
          keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
        (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)
  | arrayCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => arrays call op named symbol outside stuck dropped _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ArrayOp.table) named
                outside stuck
                (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.NatCallOp.table)
                  outside (fun op' same => op'.name_ne_arrayOp op (same.trans named))
                  (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
                    outside (fun op' same => op'.name_ne_arrayOp op (same.trans named))
                    (closed _ _ _ _ _ called)))))
          lets.1 (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)
  | selfTail allowed site header =>
      exact LocatedRecursiveWith.of_invariantPremises
        (callee.selfTailLetWith checkedProgramInput baseContext_eq site header
          (restarts allowed _ _ _
            (callsPre _ (by simp [ContractLine.countedLets]) _ _ site.value_eq)))
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact LocatedRecursiveWith.scalarGroundReadLet_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩)
        (statics := ⟨pointers, staticValue⟩) valueShape surfaceEmission slotLowering notCurrent
        infoRequired callMode referenceMode parameters signature identifierResolution notLocal
        member placed (reads _ member) lets.1
        (fun _ _ _ _ _ _ _ execution relation tied =>
          keeps.writeCounts tied relation execution.destinationLookup execution.assignment)
        (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)
  | selfTailBuffered allowed site =>
      exact LocatedRecursiveWith.of_invariantPremises
        (callee.selfTailBufferedLetWith site
          (restarts allowed _ _ _
            (callsPre _ (by simp [ContractLine.countedLets]) _ _ site.value_eq)))
  | isShared _ _ _ _ _ _ valueShape =>
      simp [ContractLine.checkCountedWith, ContractLine.checkValue,
        valueShape] at line
  | setTag => simp [ContractLine.checkCountedWith] at line
  | objectSet => simp [ContractLine.checkCountedWith] at line
  | @checkedDec objectId next base ids allowed _ runtime_eq includes release projectionIds_eq
      objectLayout decrementRefinement _ nextRecursive =>
      subst allowed runtime_eq projectionIds_eq
      obtain ⟨⟨ghost, goodTies⟩, keepsDecrement, keepsRelease, decBig, decKeeps⟩ :=
        decs rfl objectId (by simp [countedDecIds])
      have next := nextRecursive (by simpa [ContractLine.checkCountedWith] using line) lets
        callsPre (fun _ other member => decs rfl other (by simp [countedDecIds, member]))
        returnsReady.decrement_next (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedCheckedDecMpzRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (ghost := ghost) (extra := good)
          (fact := InvariantHolds invariant) (nextFact := InvariantHolds invariant)
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ checkedProgramInput
          release includes objectLayout namesNodup callee.functionNames goodTies decBig
          decKeeps keepsDecrement keepsRelease keepsPreserve
          (LocatedRecursiveWith.counted_of_withCounts next))
  | @externalDec objectId check next allowed _ includes header decrementRefinement _
      nextRecursive =>
      subst allowed
      obtain ⟨⟨ghost, goodTies⟩, keepsDecrement, keepsRelease, decBig, decKeeps⟩ :=
        decs rfl objectId (by simp [countedDecIds])
      have next := nextRecursive (by simp [ContractLine.checkCountedWith] at line; exact line.2)
        lets callsPre (fun _ other member => decs rfl other (by simp [countedDecIds, member]))
        returnsReady.decrement_next (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedEntryRelation.countedDecCallAtRecursiveWith (certified := certified)
          (primitives := { primitives with call := R }) (extra := good)
          (fact := InvariantHolds invariant) (nextFact := InvariantHolds invariant)
          (closures := false) (cells := [])
          (fun holds extraHolds => DecrementReadyAt.of_ties (goodTies extraHolds) (decBig holds))
          includes ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          checkedProgramInput header callee.functionNames decKeeps keepsDecrement keepsRelease
          keepsPreserve (fun closures_eq => absurd closures_eq Bool.false_ne_true)
          (LocatedRecursiveWith.counted_of_withCounts next))
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have outside : ∀ c ∈ checked, c.name ≠ call.name := fun c member named => by
        have value := line.1
        rw [call.value_eq] at value
        have hit : (checked.any fun d => d.name == call.name) = true :=
          List.any_eq_true.mpr ⟨c, member, by simp [named]⟩
        simp [ContractLine.checkValue, hit] at value
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        (LocatedRecursiveWith.ordinaryCallLetOn
          (precondition := fun name arguments state =>
            pre name arguments state ∧ ∀ c ∈ checked, c.name ≠ name)
          (good := fun allocation state memory =>
            WithCounts 0 good allocation state memory ∧ within allocation state memory)
          (primitives := { primitives with call := R })
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserveCounts tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.writeCounts tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          entries call found internal notTail parameterTypes variables declared mask resultType
          (fun _ _ holds evaluated => ⟨callsPre.1 _ _ call.value_eq holds evaluated, outside⟩)
          lets.1
          ((nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | natCall op call named symbol notTail outside stuck present variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => nats call op named symbol outside stuck present _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.NatCallOp.table)
                (p := primitives.withArrayCalls) named outside
                (fun _ _ _ _ withArrays =>
                  stuck _ _ _ _ (named ▸ op.call_of_withArrayCalls (named ▸ withArrays)))
                (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
                  outside (fun op' same => op'.name_ne_natCallOp op (same.trans named))
                  (closed _ _ _ _ _ called))))
          lets.1 (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)
  | presentedPrimitiveCall _ _ call notTail outside variables semantic _ nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ typed =>
            semantic.runs (WithCounts 0 good)
              (fun {_ _ _ _ _ _} relation tied => keeps.preserveCounts tied relation)
              _ _ _ _ ⟨typed.1, semantic.sourceStep outside
                (closed _ _ _ _ _ typed.2)⟩)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ => semantic.resultTyped _ _ _ _
            (semantic.sourceStep outside (closed _ _ _ _ _ called)))
          lets.1 (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)
  | exactCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
      have lets := ContractLine.countedLets_let lets
      have callsPre := ContractLine.countedLets_let callsPre
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering
          (pre := WithCounts 0 good) (post := WithCounts 0 good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserveCounts tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.writeCounts tied outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => exacts call op named symbol outside stuck dropped _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ExactOp.table)
                (p := primitives.withArrayCalls.withNatCalls) named outside
                (fun _ _ _ _ withNats =>
                  stuck _ _ _ _ (Source.Model.ExactOp.call_of_withNatCalls named withNats))
                (closed _ _ _ _ _ called)))
          lets.1 (nextRecursive line.2 lets.2 callsPre.2 decs returnsReady.letDecl_next)

/--
**The body simulation of the contract route with count steps, on the states of an invariant.**
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnExacts` at a call relation `R` contained in the
closed calls of `P` over `primitives` with the `Array` calls (`Primitives.withArrayCalls`): each of
them is a closed call with the `Nat` calls and the exact quotients as well
(`Source.closedCall_of_le`), no operation of the table of the exported `Nat` runtime functions and
no exact quotient has a call there (`TableCallsRefineAt.of_closedCall` at
`Source.Model.NatCallOp.call_of_withArrayCalls` and at
`Source.Model.ExactOp.call_of_withNatCalls`), and a call of a name that no declaration of `P`
has is a call of `primitives` with the `Array` calls (`Source.prim_of_closedCall_outside`).
-/
theorem countedFramedLocatedRecursiveOn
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
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool},
        InvariantHolds invariant source →
          CertiLean.Runtime.Increment value count check false source later →
            InvariantHolds invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr},
        InvariantHolds invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            InvariantHolds invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat},
        InvariantHolds invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            InvariantHolds invariant later)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineOn pre (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {drops tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells tails drops code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked code = true)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state ∧ (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt
                (fun allocation state memory =>
                  WithCounts 0 good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name
              function resultTyped arguments state finalState result) P functions R)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets code,
        LetPreservesWith invariant { primitives with call := R } declaration)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            InvariantHolds invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    (decs :
      drops = true → ∀ objectId ∈ countedDecIds code,
        (∃ ghost : MpzGhost,
          ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
            {memory : Memory.State},
            good allocation source memory → ghost.headed.Ties allocation source.heap memory) ∧
        KeepsDecrement good ∧ KeepsRelease good ∧
        (∀ {source : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
          {object : CertiLean.Runtime.HeapObject},
          InvariantHolds invariant source → source.read objectId = some (.heap address) →
            source.heap address = some object → ∃ value, object.payload = .mpz value) ∧
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
          {check : Bool},
          InvariantHolds invariant source → source.read objectId = some value →
            CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
              InvariantHolds invariant later)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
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
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation)) :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) invariant program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOnExacts
    checkedProgramInput baseContext_eq
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withArrays => Or.inl (Or.inl withArrays))
        (closed _ _ _ _ _ called))
    keeps keepsIncrement keepsStore keepsPreserve incKeeps scalarKeeps usizeKeeps refined arrays
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      (fun op _ _ _ _ withArrays => op.call_of_withArrayCalls withArrays) closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl (Or.inl withArrays))
      closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    ready line entries lets callsPre decs returnsReady placed reads valueTyped filled onceReads
    withinExisting withinAssign withinEntry fun allowed continuation argumentArray resultId _ =>
      (restarts allowed continuation argumentArray resultId).append_entryPremises _

/--
**The body simulation of the contract route with count steps.**

`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` without invariant: every body certified at
`counted = true` that passes `ContractLine.checkCounted` simulates under the one entry premise
`WithCounts 0 good`, for every `good` with the laws of the tie (`TieKeeps`), of an increment
(`KeepsIncrementZero`), of a scalar store (`KeepsReplaceStore`) and of target activity that keeps
every block (`KeepsPreserveTarget`), whose typed calls refine under `WithCounts 0 good`, also from
the arguments that the C functions take (`entries`). It holds for every program.
-/
theorem countedFramedLocatedRecursive_at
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
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (refined : CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext
        callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells false false code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCounted excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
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
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedFramedLocatedRecursiveOn checkedProgramInput baseContext_eq closed keeps keepsIncrement
    keepsStore keepsPreserve (invariant := none) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (within := fun _ _ _ => True)
    (CallsRefineAt.on (pre := fun _ _ _ => True) refined).and_true arrays ready line
    (entries.imp fun _ _ _ _ _ _ _ run _ =>
      run.imp fun _ ran =>
        ran.of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun dropping => nomatch dropping)
    returnsReady placed reads valueTyped filled onceReads (by intros; trivial) (by intros; trivial)
    (by intros; trivial)

end CalleeBodyReadyWith

end CountedRoute

end CertiLean.CompCert.V318.Concrete.Runtime
